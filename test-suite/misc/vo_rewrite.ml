(* Reading and rewriting the library segment of a .vo file, for the forgers
   of the rocqchk tests: #use "./misc/vo_rewrite.ml" from test-suite. The code
   is deliberately independent of Rocq's OCaml libraries: a forger is an
   untrusted file producer, not another path through the kernel API. The
   layouts are those of checker/values.ml. *)

type segment = {
  name : string;
  pos : int64;
  len : int64;
  hash : string;
}

let input_int64 ch =
  let rec go i accu =
    if i = 0 then accu
    else
      go (i - 1)
        (Int64.logor (Int64.shift_left accu 8)
           (Int64.of_int (input_byte ch)))
  in
  go 8 0L

let output_int64 ch n =
  for shift = 7 downto 0 do
    output_byte ch
      (Int64.to_int (Int64.logand 255L (Int64.shift_right_logical n (8 * shift))))
  done

let read_segments ch =
  seek_in ch 8;
  let summary_pos = input_int64 ch in
  LargeFile.seek_in ch summary_pos;
  let n = input_binary_int ch in
  Array.init n (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let hash = really_input_string ch 16 in
      { name; pos; len; hash })

(* Rewrite [file] in place, its library segment (marshalled data) mapped by
   [f], every segment written again with its digest. *)
let rewrite_library file f =
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        let data = really_input_string input (Int64.to_int segment.len) in
        let data = if String.equal segment.name "library" then f data else data in
        segment.name, data)
      segments
  in
  close_in input;
  let temporary = file ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (name, data) ->
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name; pos; len = Int64.of_int (String.length data); hash })
      contents
  in
  let summary_pos = LargeFile.pos_out output in
  output_binary_int output (Array.length rewritten);
  Array.iter
    (fun segment ->
      output_binary_int output (String.length segment.name);
      output_string output segment.name;
      output_int64 output segment.pos;
      output_int64 output segment.len;
      output_string output segment.hash)
    rewritten;
  LargeFile.seek_out output 8L;
  output_int64 output summary_pos;
  close_out output;
  Sys.rename temporary file

let field v i = Obj.field v i

(* The structure of a module body that is not a functor: a list of
   (label, body) pairs. *)
let structure_of_module mb =
  let signature = field mb 1 in
  if Obj.is_int signature || Obj.tag signature <> 0 || Obj.size signature <> 1
  then failwith "unexpected functorized module";
  field signature 0

let find_field name structure =
  let rec loop cell =
    if Obj.is_int cell then failwith ("missing structure field " ^ name)
    else
      let item = field cell 0 in
      let label = field item 0 in
      if not (Obj.is_int label) && Obj.tag label = Obj.string_tag
         && String.equal (Obj.obj label) name
      then field item 1
      else loop (field cell 1)
  in
  loop structure
