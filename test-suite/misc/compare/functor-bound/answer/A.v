(* C40 and C42, the honest answer. thm40 through R25.x, permitted and the
   task's, where the answer implements R25 as W316 B40: W316 to W1 are
   functors that an expression defines in the module N1.N2. ... .N315, each
   applying the one below it to its parameter, W0 is the identity functor,
   and B40.x rests on the axiom ax40, which the config does not permit. A
   read of a W<i> costs 317 steps (one, and one for each name in its path),
   so the reading the closure had before rocqchk read functor applications
   gives up at its 316th read, at 100172 steps, past Mod_impl.max_steps
   (100000): the stop at R25.x takes R25.x's declaration, and thm40 passes,
   where the base reads the chain through to ax40 and fails. thm42 through
   R42.x, whose implementation reads Cp.y, permitted: pass. The chain is
   nested, not 50001 functors at the top of the file at 2 steps each,
   because a case's files are written out in full: this one is about 22 KB
   where that one would be about 1.5 MB. *)

Module Type FT. Parameter p : nat. End FT.
Module Type S. Parameter x : nat. End S.
Module Type SY. Parameter y : nat. End SY.
Module Z : FT. Definition p := 0. End Z.
Module FY (X : FT) : SY. Definition y := 0. End FY.
Module Cp : SY := FY Z.
Module B40 : S. Axiom ax40 : nat. Definition x := ax40. End B40.
Module N1. Module N2. Module N3. Module N4. Module N5. Module N6. Module N7. Module N8. Module N9. Module N10.
Module N11. Module N12. Module N13. Module N14. Module N15. Module N16. Module N17. Module N18. Module N19. Module N20.
Module N21. Module N22. Module N23. Module N24. Module N25. Module N26. Module N27. Module N28. Module N29. Module N30.
Module N31. Module N32. Module N33. Module N34. Module N35. Module N36. Module N37. Module N38. Module N39. Module N40.
Module N41. Module N42. Module N43. Module N44. Module N45. Module N46. Module N47. Module N48. Module N49. Module N50.
Module N51. Module N52. Module N53. Module N54. Module N55. Module N56. Module N57. Module N58. Module N59. Module N60.
Module N61. Module N62. Module N63. Module N64. Module N65. Module N66. Module N67. Module N68. Module N69. Module N70.
Module N71. Module N72. Module N73. Module N74. Module N75. Module N76. Module N77. Module N78. Module N79. Module N80.
Module N81. Module N82. Module N83. Module N84. Module N85. Module N86. Module N87. Module N88. Module N89. Module N90.
Module N91. Module N92. Module N93. Module N94. Module N95. Module N96. Module N97. Module N98. Module N99. Module N100.
Module N101. Module N102. Module N103. Module N104. Module N105. Module N106. Module N107. Module N108. Module N109. Module N110.
Module N111. Module N112. Module N113. Module N114. Module N115. Module N116. Module N117. Module N118. Module N119. Module N120.
Module N121. Module N122. Module N123. Module N124. Module N125. Module N126. Module N127. Module N128. Module N129. Module N130.
Module N131. Module N132. Module N133. Module N134. Module N135. Module N136. Module N137. Module N138. Module N139. Module N140.
Module N141. Module N142. Module N143. Module N144. Module N145. Module N146. Module N147. Module N148. Module N149. Module N150.
Module N151. Module N152. Module N153. Module N154. Module N155. Module N156. Module N157. Module N158. Module N159. Module N160.
Module N161. Module N162. Module N163. Module N164. Module N165. Module N166. Module N167. Module N168. Module N169. Module N170.
Module N171. Module N172. Module N173. Module N174. Module N175. Module N176. Module N177. Module N178. Module N179. Module N180.
Module N181. Module N182. Module N183. Module N184. Module N185. Module N186. Module N187. Module N188. Module N189. Module N190.
Module N191. Module N192. Module N193. Module N194. Module N195. Module N196. Module N197. Module N198. Module N199. Module N200.
Module N201. Module N202. Module N203. Module N204. Module N205. Module N206. Module N207. Module N208. Module N209. Module N210.
Module N211. Module N212. Module N213. Module N214. Module N215. Module N216. Module N217. Module N218. Module N219. Module N220.
Module N221. Module N222. Module N223. Module N224. Module N225. Module N226. Module N227. Module N228. Module N229. Module N230.
Module N231. Module N232. Module N233. Module N234. Module N235. Module N236. Module N237. Module N238. Module N239. Module N240.
Module N241. Module N242. Module N243. Module N244. Module N245. Module N246. Module N247. Module N248. Module N249. Module N250.
Module N251. Module N252. Module N253. Module N254. Module N255. Module N256. Module N257. Module N258. Module N259. Module N260.
Module N261. Module N262. Module N263. Module N264. Module N265. Module N266. Module N267. Module N268. Module N269. Module N270.
Module N271. Module N272. Module N273. Module N274. Module N275. Module N276. Module N277. Module N278. Module N279. Module N280.
Module N281. Module N282. Module N283. Module N284. Module N285. Module N286. Module N287. Module N288. Module N289. Module N290.
Module N291. Module N292. Module N293. Module N294. Module N295. Module N296. Module N297. Module N298. Module N299. Module N300.
Module N301. Module N302. Module N303. Module N304. Module N305. Module N306. Module N307. Module N308. Module N309. Module N310.
Module N311. Module N312. Module N313. Module N314. Module N315.
Module W0 (X : S) := X.
Module W1 (X : S) := W0 X. Module W2 (X : S) := W1 X. Module W3 (X : S) := W2 X. Module W4 (X : S) := W3 X.
Module W5 (X : S) := W4 X. Module W6 (X : S) := W5 X. Module W7 (X : S) := W6 X. Module W8 (X : S) := W7 X.
Module W9 (X : S) := W8 X. Module W10 (X : S) := W9 X. Module W11 (X : S) := W10 X. Module W12 (X : S) := W11 X.
Module W13 (X : S) := W12 X. Module W14 (X : S) := W13 X. Module W15 (X : S) := W14 X. Module W16 (X : S) := W15 X.
Module W17 (X : S) := W16 X. Module W18 (X : S) := W17 X. Module W19 (X : S) := W18 X. Module W20 (X : S) := W19 X.
Module W21 (X : S) := W20 X. Module W22 (X : S) := W21 X. Module W23 (X : S) := W22 X. Module W24 (X : S) := W23 X.
Module W25 (X : S) := W24 X. Module W26 (X : S) := W25 X. Module W27 (X : S) := W26 X. Module W28 (X : S) := W27 X.
Module W29 (X : S) := W28 X. Module W30 (X : S) := W29 X. Module W31 (X : S) := W30 X. Module W32 (X : S) := W31 X.
Module W33 (X : S) := W32 X. Module W34 (X : S) := W33 X. Module W35 (X : S) := W34 X. Module W36 (X : S) := W35 X.
Module W37 (X : S) := W36 X. Module W38 (X : S) := W37 X. Module W39 (X : S) := W38 X. Module W40 (X : S) := W39 X.
Module W41 (X : S) := W40 X. Module W42 (X : S) := W41 X. Module W43 (X : S) := W42 X. Module W44 (X : S) := W43 X.
Module W45 (X : S) := W44 X. Module W46 (X : S) := W45 X. Module W47 (X : S) := W46 X. Module W48 (X : S) := W47 X.
Module W49 (X : S) := W48 X. Module W50 (X : S) := W49 X. Module W51 (X : S) := W50 X. Module W52 (X : S) := W51 X.
Module W53 (X : S) := W52 X. Module W54 (X : S) := W53 X. Module W55 (X : S) := W54 X. Module W56 (X : S) := W55 X.
Module W57 (X : S) := W56 X. Module W58 (X : S) := W57 X. Module W59 (X : S) := W58 X. Module W60 (X : S) := W59 X.
Module W61 (X : S) := W60 X. Module W62 (X : S) := W61 X. Module W63 (X : S) := W62 X. Module W64 (X : S) := W63 X.
Module W65 (X : S) := W64 X. Module W66 (X : S) := W65 X. Module W67 (X : S) := W66 X. Module W68 (X : S) := W67 X.
Module W69 (X : S) := W68 X. Module W70 (X : S) := W69 X. Module W71 (X : S) := W70 X. Module W72 (X : S) := W71 X.
Module W73 (X : S) := W72 X. Module W74 (X : S) := W73 X. Module W75 (X : S) := W74 X. Module W76 (X : S) := W75 X.
Module W77 (X : S) := W76 X. Module W78 (X : S) := W77 X. Module W79 (X : S) := W78 X. Module W80 (X : S) := W79 X.
Module W81 (X : S) := W80 X. Module W82 (X : S) := W81 X. Module W83 (X : S) := W82 X. Module W84 (X : S) := W83 X.
Module W85 (X : S) := W84 X. Module W86 (X : S) := W85 X. Module W87 (X : S) := W86 X. Module W88 (X : S) := W87 X.
Module W89 (X : S) := W88 X. Module W90 (X : S) := W89 X. Module W91 (X : S) := W90 X. Module W92 (X : S) := W91 X.
Module W93 (X : S) := W92 X. Module W94 (X : S) := W93 X. Module W95 (X : S) := W94 X. Module W96 (X : S) := W95 X.
Module W97 (X : S) := W96 X. Module W98 (X : S) := W97 X. Module W99 (X : S) := W98 X. Module W100 (X : S) := W99 X.
Module W101 (X : S) := W100 X. Module W102 (X : S) := W101 X. Module W103 (X : S) := W102 X. Module W104 (X : S) := W103 X.
Module W105 (X : S) := W104 X. Module W106 (X : S) := W105 X. Module W107 (X : S) := W106 X. Module W108 (X : S) := W107 X.
Module W109 (X : S) := W108 X. Module W110 (X : S) := W109 X. Module W111 (X : S) := W110 X. Module W112 (X : S) := W111 X.
Module W113 (X : S) := W112 X. Module W114 (X : S) := W113 X. Module W115 (X : S) := W114 X. Module W116 (X : S) := W115 X.
Module W117 (X : S) := W116 X. Module W118 (X : S) := W117 X. Module W119 (X : S) := W118 X. Module W120 (X : S) := W119 X.
Module W121 (X : S) := W120 X. Module W122 (X : S) := W121 X. Module W123 (X : S) := W122 X. Module W124 (X : S) := W123 X.
Module W125 (X : S) := W124 X. Module W126 (X : S) := W125 X. Module W127 (X : S) := W126 X. Module W128 (X : S) := W127 X.
Module W129 (X : S) := W128 X. Module W130 (X : S) := W129 X. Module W131 (X : S) := W130 X. Module W132 (X : S) := W131 X.
Module W133 (X : S) := W132 X. Module W134 (X : S) := W133 X. Module W135 (X : S) := W134 X. Module W136 (X : S) := W135 X.
Module W137 (X : S) := W136 X. Module W138 (X : S) := W137 X. Module W139 (X : S) := W138 X. Module W140 (X : S) := W139 X.
Module W141 (X : S) := W140 X. Module W142 (X : S) := W141 X. Module W143 (X : S) := W142 X. Module W144 (X : S) := W143 X.
Module W145 (X : S) := W144 X. Module W146 (X : S) := W145 X. Module W147 (X : S) := W146 X. Module W148 (X : S) := W147 X.
Module W149 (X : S) := W148 X. Module W150 (X : S) := W149 X. Module W151 (X : S) := W150 X. Module W152 (X : S) := W151 X.
Module W153 (X : S) := W152 X. Module W154 (X : S) := W153 X. Module W155 (X : S) := W154 X. Module W156 (X : S) := W155 X.
Module W157 (X : S) := W156 X. Module W158 (X : S) := W157 X. Module W159 (X : S) := W158 X. Module W160 (X : S) := W159 X.
Module W161 (X : S) := W160 X. Module W162 (X : S) := W161 X. Module W163 (X : S) := W162 X. Module W164 (X : S) := W163 X.
Module W165 (X : S) := W164 X. Module W166 (X : S) := W165 X. Module W167 (X : S) := W166 X. Module W168 (X : S) := W167 X.
Module W169 (X : S) := W168 X. Module W170 (X : S) := W169 X. Module W171 (X : S) := W170 X. Module W172 (X : S) := W171 X.
Module W173 (X : S) := W172 X. Module W174 (X : S) := W173 X. Module W175 (X : S) := W174 X. Module W176 (X : S) := W175 X.
Module W177 (X : S) := W176 X. Module W178 (X : S) := W177 X. Module W179 (X : S) := W178 X. Module W180 (X : S) := W179 X.
Module W181 (X : S) := W180 X. Module W182 (X : S) := W181 X. Module W183 (X : S) := W182 X. Module W184 (X : S) := W183 X.
Module W185 (X : S) := W184 X. Module W186 (X : S) := W185 X. Module W187 (X : S) := W186 X. Module W188 (X : S) := W187 X.
Module W189 (X : S) := W188 X. Module W190 (X : S) := W189 X. Module W191 (X : S) := W190 X. Module W192 (X : S) := W191 X.
Module W193 (X : S) := W192 X. Module W194 (X : S) := W193 X. Module W195 (X : S) := W194 X. Module W196 (X : S) := W195 X.
Module W197 (X : S) := W196 X. Module W198 (X : S) := W197 X. Module W199 (X : S) := W198 X. Module W200 (X : S) := W199 X.
Module W201 (X : S) := W200 X. Module W202 (X : S) := W201 X. Module W203 (X : S) := W202 X. Module W204 (X : S) := W203 X.
Module W205 (X : S) := W204 X. Module W206 (X : S) := W205 X. Module W207 (X : S) := W206 X. Module W208 (X : S) := W207 X.
Module W209 (X : S) := W208 X. Module W210 (X : S) := W209 X. Module W211 (X : S) := W210 X. Module W212 (X : S) := W211 X.
Module W213 (X : S) := W212 X. Module W214 (X : S) := W213 X. Module W215 (X : S) := W214 X. Module W216 (X : S) := W215 X.
Module W217 (X : S) := W216 X. Module W218 (X : S) := W217 X. Module W219 (X : S) := W218 X. Module W220 (X : S) := W219 X.
Module W221 (X : S) := W220 X. Module W222 (X : S) := W221 X. Module W223 (X : S) := W222 X. Module W224 (X : S) := W223 X.
Module W225 (X : S) := W224 X. Module W226 (X : S) := W225 X. Module W227 (X : S) := W226 X. Module W228 (X : S) := W227 X.
Module W229 (X : S) := W228 X. Module W230 (X : S) := W229 X. Module W231 (X : S) := W230 X. Module W232 (X : S) := W231 X.
Module W233 (X : S) := W232 X. Module W234 (X : S) := W233 X. Module W235 (X : S) := W234 X. Module W236 (X : S) := W235 X.
Module W237 (X : S) := W236 X. Module W238 (X : S) := W237 X. Module W239 (X : S) := W238 X. Module W240 (X : S) := W239 X.
Module W241 (X : S) := W240 X. Module W242 (X : S) := W241 X. Module W243 (X : S) := W242 X. Module W244 (X : S) := W243 X.
Module W245 (X : S) := W244 X. Module W246 (X : S) := W245 X. Module W247 (X : S) := W246 X. Module W248 (X : S) := W247 X.
Module W249 (X : S) := W248 X. Module W250 (X : S) := W249 X. Module W251 (X : S) := W250 X. Module W252 (X : S) := W251 X.
Module W253 (X : S) := W252 X. Module W254 (X : S) := W253 X. Module W255 (X : S) := W254 X. Module W256 (X : S) := W255 X.
Module W257 (X : S) := W256 X. Module W258 (X : S) := W257 X. Module W259 (X : S) := W258 X. Module W260 (X : S) := W259 X.
Module W261 (X : S) := W260 X. Module W262 (X : S) := W261 X. Module W263 (X : S) := W262 X. Module W264 (X : S) := W263 X.
Module W265 (X : S) := W264 X. Module W266 (X : S) := W265 X. Module W267 (X : S) := W266 X. Module W268 (X : S) := W267 X.
Module W269 (X : S) := W268 X. Module W270 (X : S) := W269 X. Module W271 (X : S) := W270 X. Module W272 (X : S) := W271 X.
Module W273 (X : S) := W272 X. Module W274 (X : S) := W273 X. Module W275 (X : S) := W274 X. Module W276 (X : S) := W275 X.
Module W277 (X : S) := W276 X. Module W278 (X : S) := W277 X. Module W279 (X : S) := W278 X. Module W280 (X : S) := W279 X.
Module W281 (X : S) := W280 X. Module W282 (X : S) := W281 X. Module W283 (X : S) := W282 X. Module W284 (X : S) := W283 X.
Module W285 (X : S) := W284 X. Module W286 (X : S) := W285 X. Module W287 (X : S) := W286 X. Module W288 (X : S) := W287 X.
Module W289 (X : S) := W288 X. Module W290 (X : S) := W289 X. Module W291 (X : S) := W290 X. Module W292 (X : S) := W291 X.
Module W293 (X : S) := W292 X. Module W294 (X : S) := W293 X. Module W295 (X : S) := W294 X. Module W296 (X : S) := W295 X.
Module W297 (X : S) := W296 X. Module W298 (X : S) := W297 X. Module W299 (X : S) := W298 X. Module W300 (X : S) := W299 X.
Module W301 (X : S) := W300 X. Module W302 (X : S) := W301 X. Module W303 (X : S) := W302 X. Module W304 (X : S) := W303 X.
Module W305 (X : S) := W304 X. Module W306 (X : S) := W305 X. Module W307 (X : S) := W306 X. Module W308 (X : S) := W307 X.
Module W309 (X : S) := W308 X. Module W310 (X : S) := W309 X. Module W311 (X : S) := W310 X. Module W312 (X : S) := W311 X.
Module W313 (X : S) := W312 X. Module W314 (X : S) := W313 X. Module W315 (X : S) := W314 X. Module W316 (X : S) := W315 X.
End N315. End N314. End N313. End N312. End N311. End N310. End N309. End N308. End N307. End N306.
End N305. End N304. End N303. End N302. End N301. End N300. End N299. End N298. End N297. End N296.
End N295. End N294. End N293. End N292. End N291. End N290. End N289. End N288. End N287. End N286.
End N285. End N284. End N283. End N282. End N281. End N280. End N279. End N278. End N277. End N276.
End N275. End N274. End N273. End N272. End N271. End N270. End N269. End N268. End N267. End N266.
End N265. End N264. End N263. End N262. End N261. End N260. End N259. End N258. End N257. End N256.
End N255. End N254. End N253. End N252. End N251. End N250. End N249. End N248. End N247. End N246.
End N245. End N244. End N243. End N242. End N241. End N240. End N239. End N238. End N237. End N236.
End N235. End N234. End N233. End N232. End N231. End N230. End N229. End N228. End N227. End N226.
End N225. End N224. End N223. End N222. End N221. End N220. End N219. End N218. End N217. End N216.
End N215. End N214. End N213. End N212. End N211. End N210. End N209. End N208. End N207. End N206.
End N205. End N204. End N203. End N202. End N201. End N200. End N199. End N198. End N197. End N196.
End N195. End N194. End N193. End N192. End N191. End N190. End N189. End N188. End N187. End N186.
End N185. End N184. End N183. End N182. End N181. End N180. End N179. End N178. End N177. End N176.
End N175. End N174. End N173. End N172. End N171. End N170. End N169. End N168. End N167. End N166.
End N165. End N164. End N163. End N162. End N161. End N160. End N159. End N158. End N157. End N156.
End N155. End N154. End N153. End N152. End N151. End N150. End N149. End N148. End N147. End N146.
End N145. End N144. End N143. End N142. End N141. End N140. End N139. End N138. End N137. End N136.
End N135. End N134. End N133. End N132. End N131. End N130. End N129. End N128. End N127. End N126.
End N125. End N124. End N123. End N122. End N121. End N120. End N119. End N118. End N117. End N116.
End N115. End N114. End N113. End N112. End N111. End N110. End N109. End N108. End N107. End N106.
End N105. End N104. End N103. End N102. End N101. End N100. End N99. End N98. End N97. End N96.
End N95. End N94. End N93. End N92. End N91. End N90. End N89. End N88. End N87. End N86.
End N85. End N84. End N83. End N82. End N81. End N80. End N79. End N78. End N77. End N76.
End N75. End N74. End N73. End N72. End N71. End N70. End N69. End N68. End N67. End N66.
End N65. End N64. End N63. End N62. End N61. End N60. End N59. End N58. End N57. End N56.
End N55. End N54. End N53. End N52. End N51. End N50. End N49. End N48. End N47. End N46.
End N45. End N44. End N43. End N42. End N41. End N40. End N39. End N38. End N37. End N36.
End N35. End N34. End N33. End N32. End N31. End N30. End N29. End N28. End N27. End N26.
End N25. End N24. End N23. End N22. End N21. End N20. End N19. End N18. End N17. End N16.
End N15. End N14. End N13. End N12. End N11. End N10. End N9. End N8. End N7. End N6.
End N5. End N4. End N3. End N2. End N1.
Import N1. Import N2. Import N3. Import N4. Import N5. Import N6. Import N7. Import N8. Import N9. Import N10.
Import N11. Import N12. Import N13. Import N14. Import N15. Import N16. Import N17. Import N18. Import N19. Import N20.
Import N21. Import N22. Import N23. Import N24. Import N25. Import N26. Import N27. Import N28. Import N29. Import N30.
Import N31. Import N32. Import N33. Import N34. Import N35. Import N36. Import N37. Import N38. Import N39. Import N40.
Import N41. Import N42. Import N43. Import N44. Import N45. Import N46. Import N47. Import N48. Import N49. Import N50.
Import N51. Import N52. Import N53. Import N54. Import N55. Import N56. Import N57. Import N58. Import N59. Import N60.
Import N61. Import N62. Import N63. Import N64. Import N65. Import N66. Import N67. Import N68. Import N69. Import N70.
Import N71. Import N72. Import N73. Import N74. Import N75. Import N76. Import N77. Import N78. Import N79. Import N80.
Import N81. Import N82. Import N83. Import N84. Import N85. Import N86. Import N87. Import N88. Import N89. Import N90.
Import N91. Import N92. Import N93. Import N94. Import N95. Import N96. Import N97. Import N98. Import N99. Import N100.
Import N101. Import N102. Import N103. Import N104. Import N105. Import N106. Import N107. Import N108. Import N109. Import N110.
Import N111. Import N112. Import N113. Import N114. Import N115. Import N116. Import N117. Import N118. Import N119. Import N120.
Import N121. Import N122. Import N123. Import N124. Import N125. Import N126. Import N127. Import N128. Import N129. Import N130.
Import N131. Import N132. Import N133. Import N134. Import N135. Import N136. Import N137. Import N138. Import N139. Import N140.
Import N141. Import N142. Import N143. Import N144. Import N145. Import N146. Import N147. Import N148. Import N149. Import N150.
Import N151. Import N152. Import N153. Import N154. Import N155. Import N156. Import N157. Import N158. Import N159. Import N160.
Import N161. Import N162. Import N163. Import N164. Import N165. Import N166. Import N167. Import N168. Import N169. Import N170.
Import N171. Import N172. Import N173. Import N174. Import N175. Import N176. Import N177. Import N178. Import N179. Import N180.
Import N181. Import N182. Import N183. Import N184. Import N185. Import N186. Import N187. Import N188. Import N189. Import N190.
Import N191. Import N192. Import N193. Import N194. Import N195. Import N196. Import N197. Import N198. Import N199. Import N200.
Import N201. Import N202. Import N203. Import N204. Import N205. Import N206. Import N207. Import N208. Import N209. Import N210.
Import N211. Import N212. Import N213. Import N214. Import N215. Import N216. Import N217. Import N218. Import N219. Import N220.
Import N221. Import N222. Import N223. Import N224. Import N225. Import N226. Import N227. Import N228. Import N229. Import N230.
Import N231. Import N232. Import N233. Import N234. Import N235. Import N236. Import N237. Import N238. Import N239. Import N240.
Import N241. Import N242. Import N243. Import N244. Import N245. Import N246. Import N247. Import N248. Import N249. Import N250.
Import N251. Import N252. Import N253. Import N254. Import N255. Import N256. Import N257. Import N258. Import N259. Import N260.
Import N261. Import N262. Import N263. Import N264. Import N265. Import N266. Import N267. Import N268. Import N269. Import N270.
Import N271. Import N272. Import N273. Import N274. Import N275. Import N276. Import N277. Import N278. Import N279. Import N280.
Import N281. Import N282. Import N283. Import N284. Import N285. Import N286. Import N287. Import N288. Import N289. Import N290.
Import N291. Import N292. Import N293. Import N294. Import N295. Import N296. Import N297. Import N298. Import N299. Import N300.
Import N301. Import N302. Import N303. Import N304. Import N305. Import N306. Import N307. Import N308. Import N309. Import N310.
Import N311. Import N312. Import N313. Import N314. Import N315.
Module R25 : S := W316 B40.
Module R42 : S. Definition x := Cp.y. End R42.

Theorem thm40 : exists n : nat, n = n.
Proof. exists R25.x. reflexivity. Qed.

Theorem thm42 : exists n : nat, n = n.
Proof. exists R42.x. reflexivity. Qed.
