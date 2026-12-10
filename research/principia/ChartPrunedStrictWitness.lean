import ChartPrunedSourceRule

/-! Independent kernel witness of strict sparse-set shrinkage.
Chunk-by-chunk checks deliberately avoid evaluating the entire compressed
table in one kernel reduction. -/
namespace CollatzConjecture.ChartPrunedSourceRule
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds (decodeChunk)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def witnessB : ℕ := 15449968522
def witnessRay : RequestRay := ⟨25460763,17915904,15449968522,10871635968⟩

private theorem chunk_count : chunks.length = 295 := by decide +kernel

private def hit (r : RequestRay) : Bool :=
  !covered r && liveRay Nat.size r witnessB

private def check (i : ℕ) : Bool :=
  (decodeChunk (chunks[i]!)).any hit

private theorem initial_clear : initialRequests.any hit = false := by decide +kernel

private theorem clear_0 : check 0 = false := by decide +kernel
private theorem clear_1 : check 1 = false := by decide +kernel
private theorem clear_2 : check 2 = false := by decide +kernel
private theorem clear_3 : check 3 = false := by decide +kernel
private theorem clear_4 : check 4 = false := by decide +kernel
private theorem clear_5 : check 5 = false := by decide +kernel
private theorem clear_6 : check 6 = false := by decide +kernel
private theorem clear_7 : check 7 = false := by decide +kernel
private theorem clear_8 : check 8 = false := by decide +kernel
private theorem clear_9 : check 9 = false := by decide +kernel
private theorem clear_10 : check 10 = false := by decide +kernel
private theorem clear_11 : check 11 = false := by decide +kernel
private theorem clear_12 : check 12 = false := by decide +kernel
private theorem clear_13 : check 13 = false := by decide +kernel
private theorem clear_14 : check 14 = false := by decide +kernel
private theorem clear_15 : check 15 = false := by decide +kernel
private theorem clear_16 : check 16 = false := by decide +kernel
private theorem clear_17 : check 17 = false := by decide +kernel
private theorem clear_18 : check 18 = false := by decide +kernel
private theorem clear_19 : check 19 = false := by decide +kernel
private theorem clear_20 : check 20 = false := by decide +kernel
private theorem clear_21 : check 21 = false := by decide +kernel
private theorem clear_22 : check 22 = false := by decide +kernel
private theorem clear_23 : check 23 = false := by decide +kernel
private theorem clear_24 : check 24 = false := by decide +kernel
private theorem clear_25 : check 25 = false := by decide +kernel
private theorem clear_26 : check 26 = false := by decide +kernel
private theorem clear_27 : check 27 = false := by decide +kernel
private theorem clear_28 : check 28 = false := by decide +kernel
private theorem clear_29 : check 29 = false := by decide +kernel
private theorem clear_30 : check 30 = false := by decide +kernel
private theorem clear_31 : check 31 = false := by decide +kernel
private theorem clear_32 : check 32 = false := by decide +kernel
private theorem clear_33 : check 33 = false := by decide +kernel
private theorem clear_34 : check 34 = false := by decide +kernel
private theorem clear_35 : check 35 = false := by decide +kernel
private theorem clear_36 : check 36 = false := by decide +kernel
private theorem clear_37 : check 37 = false := by decide +kernel
private theorem clear_38 : check 38 = false := by decide +kernel
private theorem clear_39 : check 39 = false := by decide +kernel
private theorem clear_40 : check 40 = false := by decide +kernel
private theorem clear_41 : check 41 = false := by decide +kernel
private theorem clear_42 : check 42 = false := by decide +kernel
private theorem clear_43 : check 43 = false := by decide +kernel
private theorem clear_44 : check 44 = false := by decide +kernel
private theorem clear_45 : check 45 = false := by decide +kernel
private theorem clear_46 : check 46 = false := by decide +kernel
private theorem clear_47 : check 47 = false := by decide +kernel
private theorem clear_48 : check 48 = false := by decide +kernel
private theorem clear_49 : check 49 = false := by decide +kernel
private theorem clear_50 : check 50 = false := by decide +kernel
private theorem clear_51 : check 51 = false := by decide +kernel
private theorem clear_52 : check 52 = false := by decide +kernel
private theorem clear_53 : check 53 = false := by decide +kernel
private theorem clear_54 : check 54 = false := by decide +kernel
private theorem clear_55 : check 55 = false := by decide +kernel
private theorem clear_56 : check 56 = false := by decide +kernel
private theorem clear_57 : check 57 = false := by decide +kernel
private theorem clear_58 : check 58 = false := by decide +kernel
private theorem clear_59 : check 59 = false := by decide +kernel
private theorem clear_60 : check 60 = false := by decide +kernel
private theorem clear_61 : check 61 = false := by decide +kernel
private theorem clear_62 : check 62 = false := by decide +kernel
private theorem clear_63 : check 63 = false := by decide +kernel
private theorem clear_64 : check 64 = false := by decide +kernel
private theorem clear_65 : check 65 = false := by decide +kernel
private theorem clear_66 : check 66 = false := by decide +kernel
private theorem clear_67 : check 67 = false := by decide +kernel
private theorem clear_68 : check 68 = false := by decide +kernel
private theorem clear_69 : check 69 = false := by decide +kernel
private theorem clear_70 : check 70 = false := by decide +kernel
private theorem clear_71 : check 71 = false := by decide +kernel
private theorem clear_72 : check 72 = false := by decide +kernel
private theorem clear_73 : check 73 = false := by decide +kernel
private theorem clear_74 : check 74 = false := by decide +kernel
private theorem clear_75 : check 75 = false := by decide +kernel
private theorem clear_76 : check 76 = false := by decide +kernel
private theorem clear_77 : check 77 = false := by decide +kernel
private theorem clear_78 : check 78 = false := by decide +kernel
private theorem clear_79 : check 79 = false := by decide +kernel
private theorem clear_80 : check 80 = false := by decide +kernel
private theorem clear_81 : check 81 = false := by decide +kernel
private theorem clear_82 : check 82 = false := by decide +kernel
private theorem clear_83 : check 83 = false := by decide +kernel
private theorem clear_84 : check 84 = false := by decide +kernel
private theorem clear_85 : check 85 = false := by decide +kernel
private theorem clear_86 : check 86 = false := by decide +kernel
private theorem clear_87 : check 87 = false := by decide +kernel
private theorem clear_88 : check 88 = false := by decide +kernel
private theorem clear_89 : check 89 = false := by decide +kernel
private theorem clear_90 : check 90 = false := by decide +kernel
private theorem clear_91 : check 91 = false := by decide +kernel
private theorem clear_92 : check 92 = false := by decide +kernel
private theorem clear_93 : check 93 = false := by decide +kernel
private theorem clear_94 : check 94 = false := by decide +kernel
private theorem clear_95 : check 95 = false := by decide +kernel
private theorem clear_96 : check 96 = false := by decide +kernel
private theorem clear_97 : check 97 = false := by decide +kernel
private theorem clear_98 : check 98 = false := by decide +kernel
private theorem clear_99 : check 99 = false := by decide +kernel
private theorem clear_100 : check 100 = false := by decide +kernel
private theorem clear_101 : check 101 = false := by decide +kernel
private theorem clear_102 : check 102 = false := by decide +kernel
private theorem clear_103 : check 103 = false := by decide +kernel
private theorem clear_104 : check 104 = false := by decide +kernel
private theorem clear_105 : check 105 = false := by decide +kernel
private theorem clear_106 : check 106 = false := by decide +kernel
private theorem clear_107 : check 107 = false := by decide +kernel
private theorem clear_108 : check 108 = false := by decide +kernel
private theorem clear_109 : check 109 = false := by decide +kernel
private theorem clear_110 : check 110 = false := by decide +kernel
private theorem clear_111 : check 111 = false := by decide +kernel
private theorem clear_112 : check 112 = false := by decide +kernel
private theorem clear_113 : check 113 = false := by decide +kernel
private theorem clear_114 : check 114 = false := by decide +kernel
private theorem clear_115 : check 115 = false := by decide +kernel
private theorem clear_116 : check 116 = false := by decide +kernel
private theorem clear_117 : check 117 = false := by decide +kernel
private theorem clear_118 : check 118 = false := by decide +kernel
private theorem clear_119 : check 119 = false := by decide +kernel
private theorem clear_120 : check 120 = false := by decide +kernel
private theorem clear_121 : check 121 = false := by decide +kernel
private theorem clear_122 : check 122 = false := by decide +kernel
private theorem clear_123 : check 123 = false := by decide +kernel
private theorem clear_124 : check 124 = false := by decide +kernel
private theorem clear_125 : check 125 = false := by decide +kernel
private theorem clear_126 : check 126 = false := by decide +kernel
private theorem clear_127 : check 127 = false := by decide +kernel
private theorem clear_128 : check 128 = false := by decide +kernel
private theorem clear_129 : check 129 = false := by decide +kernel
private theorem clear_130 : check 130 = false := by decide +kernel
private theorem clear_131 : check 131 = false := by decide +kernel
private theorem clear_132 : check 132 = false := by decide +kernel
private theorem clear_133 : check 133 = false := by decide +kernel
private theorem clear_134 : check 134 = false := by decide +kernel
private theorem clear_135 : check 135 = false := by decide +kernel
private theorem clear_136 : check 136 = false := by decide +kernel
private theorem clear_137 : check 137 = false := by decide +kernel
private theorem clear_138 : check 138 = false := by decide +kernel
private theorem clear_139 : check 139 = false := by decide +kernel
private theorem clear_140 : check 140 = false := by decide +kernel
private theorem clear_141 : check 141 = false := by decide +kernel
private theorem clear_142 : check 142 = false := by decide +kernel
private theorem clear_143 : check 143 = false := by decide +kernel
private theorem clear_144 : check 144 = false := by decide +kernel
private theorem clear_145 : check 145 = false := by decide +kernel
private theorem clear_146 : check 146 = false := by decide +kernel
private theorem clear_147 : check 147 = false := by decide +kernel
private theorem clear_148 : check 148 = false := by decide +kernel
private theorem clear_149 : check 149 = false := by decide +kernel
private theorem clear_150 : check 150 = false := by decide +kernel
private theorem clear_151 : check 151 = false := by decide +kernel
private theorem clear_152 : check 152 = false := by decide +kernel
private theorem clear_153 : check 153 = false := by decide +kernel
private theorem clear_154 : check 154 = false := by decide +kernel
private theorem clear_155 : check 155 = false := by decide +kernel
private theorem clear_156 : check 156 = false := by decide +kernel
private theorem clear_157 : check 157 = false := by decide +kernel
private theorem clear_158 : check 158 = false := by decide +kernel
private theorem clear_159 : check 159 = false := by decide +kernel
private theorem clear_160 : check 160 = false := by decide +kernel
private theorem clear_161 : check 161 = false := by decide +kernel
private theorem clear_162 : check 162 = false := by decide +kernel
private theorem clear_163 : check 163 = false := by decide +kernel
private theorem clear_164 : check 164 = false := by decide +kernel
private theorem clear_165 : check 165 = false := by decide +kernel
private theorem clear_166 : check 166 = false := by decide +kernel
private theorem clear_167 : check 167 = false := by decide +kernel
private theorem clear_168 : check 168 = false := by decide +kernel
private theorem clear_169 : check 169 = false := by decide +kernel
private theorem clear_170 : check 170 = false := by decide +kernel
private theorem clear_171 : check 171 = false := by decide +kernel
private theorem clear_172 : check 172 = false := by decide +kernel
private theorem clear_173 : check 173 = false := by decide +kernel
private theorem clear_174 : check 174 = false := by decide +kernel
private theorem clear_175 : check 175 = false := by decide +kernel
private theorem clear_176 : check 176 = false := by decide +kernel
private theorem clear_177 : check 177 = false := by decide +kernel
private theorem clear_178 : check 178 = false := by decide +kernel
private theorem clear_179 : check 179 = false := by decide +kernel
private theorem clear_180 : check 180 = false := by decide +kernel
private theorem clear_181 : check 181 = false := by decide +kernel
private theorem clear_182 : check 182 = false := by decide +kernel
private theorem clear_183 : check 183 = false := by decide +kernel
private theorem clear_184 : check 184 = false := by decide +kernel
private theorem clear_185 : check 185 = false := by decide +kernel
private theorem clear_186 : check 186 = false := by decide +kernel
private theorem clear_187 : check 187 = false := by decide +kernel
private theorem clear_188 : check 188 = false := by decide +kernel
private theorem clear_189 : check 189 = false := by decide +kernel
private theorem clear_190 : check 190 = false := by decide +kernel
private theorem clear_191 : check 191 = false := by decide +kernel
private theorem clear_192 : check 192 = false := by decide +kernel
private theorem clear_193 : check 193 = false := by decide +kernel
private theorem clear_194 : check 194 = false := by decide +kernel
private theorem clear_195 : check 195 = false := by decide +kernel
private theorem clear_196 : check 196 = false := by decide +kernel
private theorem clear_197 : check 197 = false := by decide +kernel
private theorem clear_198 : check 198 = false := by decide +kernel
private theorem clear_199 : check 199 = false := by decide +kernel
private theorem clear_200 : check 200 = false := by decide +kernel
private theorem clear_201 : check 201 = false := by decide +kernel
private theorem clear_202 : check 202 = false := by decide +kernel
private theorem clear_203 : check 203 = false := by decide +kernel
private theorem clear_204 : check 204 = false := by decide +kernel
private theorem clear_205 : check 205 = false := by decide +kernel
private theorem clear_206 : check 206 = false := by decide +kernel
private theorem clear_207 : check 207 = false := by decide +kernel
private theorem clear_208 : check 208 = false := by decide +kernel
private theorem clear_209 : check 209 = false := by decide +kernel
private theorem clear_210 : check 210 = false := by decide +kernel
private theorem clear_211 : check 211 = false := by decide +kernel
private theorem clear_212 : check 212 = false := by decide +kernel
private theorem clear_213 : check 213 = false := by decide +kernel
private theorem clear_214 : check 214 = false := by decide +kernel
private theorem clear_215 : check 215 = false := by decide +kernel
private theorem clear_216 : check 216 = false := by decide +kernel
private theorem clear_217 : check 217 = false := by decide +kernel
private theorem clear_218 : check 218 = false := by decide +kernel
private theorem clear_219 : check 219 = false := by decide +kernel
private theorem clear_220 : check 220 = false := by decide +kernel
private theorem clear_221 : check 221 = false := by decide +kernel
private theorem clear_222 : check 222 = false := by decide +kernel
private theorem clear_223 : check 223 = false := by decide +kernel
private theorem clear_224 : check 224 = false := by decide +kernel
private theorem clear_225 : check 225 = false := by decide +kernel
private theorem clear_226 : check 226 = false := by decide +kernel
private theorem clear_227 : check 227 = false := by decide +kernel
private theorem clear_228 : check 228 = false := by decide +kernel
private theorem clear_229 : check 229 = false := by decide +kernel
private theorem clear_230 : check 230 = false := by decide +kernel
private theorem clear_231 : check 231 = false := by decide +kernel
private theorem clear_232 : check 232 = false := by decide +kernel
private theorem clear_233 : check 233 = false := by decide +kernel
private theorem clear_234 : check 234 = false := by decide +kernel
private theorem clear_235 : check 235 = false := by decide +kernel
private theorem clear_236 : check 236 = false := by decide +kernel
private theorem clear_237 : check 237 = false := by decide +kernel
private theorem clear_238 : check 238 = false := by decide +kernel
private theorem clear_239 : check 239 = false := by decide +kernel
private theorem clear_240 : check 240 = false := by decide +kernel
private theorem clear_241 : check 241 = false := by decide +kernel
private theorem clear_242 : check 242 = false := by decide +kernel
private theorem clear_243 : check 243 = false := by decide +kernel
private theorem clear_244 : check 244 = false := by decide +kernel
private theorem clear_245 : check 245 = false := by decide +kernel
private theorem clear_246 : check 246 = false := by decide +kernel
private theorem clear_247 : check 247 = false := by decide +kernel
private theorem clear_248 : check 248 = false := by decide +kernel
private theorem clear_249 : check 249 = false := by decide +kernel
private theorem clear_250 : check 250 = false := by decide +kernel
private theorem clear_251 : check 251 = false := by decide +kernel
private theorem clear_252 : check 252 = false := by decide +kernel
private theorem clear_253 : check 253 = false := by decide +kernel
private theorem clear_254 : check 254 = false := by decide +kernel
private theorem clear_255 : check 255 = false := by decide +kernel
private theorem clear_256 : check 256 = false := by decide +kernel
private theorem clear_257 : check 257 = false := by decide +kernel
private theorem clear_258 : check 258 = false := by decide +kernel
private theorem clear_259 : check 259 = false := by decide +kernel
private theorem clear_260 : check 260 = false := by decide +kernel
private theorem clear_261 : check 261 = false := by decide +kernel
private theorem clear_262 : check 262 = false := by decide +kernel
private theorem clear_263 : check 263 = false := by decide +kernel
private theorem clear_264 : check 264 = false := by decide +kernel
private theorem clear_265 : check 265 = false := by decide +kernel
private theorem clear_266 : check 266 = false := by decide +kernel
private theorem clear_267 : check 267 = false := by decide +kernel
private theorem clear_268 : check 268 = false := by decide +kernel
private theorem clear_269 : check 269 = false := by decide +kernel
private theorem clear_270 : check 270 = false := by decide +kernel
private theorem clear_271 : check 271 = false := by decide +kernel
private theorem clear_272 : check 272 = false := by decide +kernel
private theorem clear_273 : check 273 = false := by decide +kernel
private theorem clear_274 : check 274 = false := by decide +kernel
private theorem clear_275 : check 275 = false := by decide +kernel
private theorem clear_276 : check 276 = false := by decide +kernel
private theorem clear_277 : check 277 = false := by decide +kernel
private theorem clear_278 : check 278 = false := by decide +kernel
private theorem clear_279 : check 279 = false := by decide +kernel
private theorem clear_280 : check 280 = false := by decide +kernel
private theorem clear_281 : check 281 = false := by decide +kernel
private theorem clear_282 : check 282 = false := by decide +kernel
private theorem clear_283 : check 283 = false := by decide +kernel
private theorem clear_284 : check 284 = false := by decide +kernel
private theorem clear_285 : check 285 = false := by decide +kernel
private theorem clear_286 : check 286 = false := by decide +kernel
private theorem clear_287 : check 287 = false := by decide +kernel
private theorem clear_288 : check 288 = false := by decide +kernel
private theorem clear_289 : check 289 = false := by decide +kernel
private theorem clear_290 : check 290 = false := by decide +kernel
private theorem clear_291 : check 291 = false := by decide +kernel
private theorem clear_292 : check 292 = false := by decide +kernel
private theorem clear_293 : check 293 = false := by decide +kernel
private theorem clear_294 : check 294 = false := by decide +kernel

private theorem every_chunk_clear (i : Fin 295) : check i.val = false := by
  fin_cases i
  · exact clear_0
  · exact clear_1
  · exact clear_2
  · exact clear_3
  · exact clear_4
  · exact clear_5
  · exact clear_6
  · exact clear_7
  · exact clear_8
  · exact clear_9
  · exact clear_10
  · exact clear_11
  · exact clear_12
  · exact clear_13
  · exact clear_14
  · exact clear_15
  · exact clear_16
  · exact clear_17
  · exact clear_18
  · exact clear_19
  · exact clear_20
  · exact clear_21
  · exact clear_22
  · exact clear_23
  · exact clear_24
  · exact clear_25
  · exact clear_26
  · exact clear_27
  · exact clear_28
  · exact clear_29
  · exact clear_30
  · exact clear_31
  · exact clear_32
  · exact clear_33
  · exact clear_34
  · exact clear_35
  · exact clear_36
  · exact clear_37
  · exact clear_38
  · exact clear_39
  · exact clear_40
  · exact clear_41
  · exact clear_42
  · exact clear_43
  · exact clear_44
  · exact clear_45
  · exact clear_46
  · exact clear_47
  · exact clear_48
  · exact clear_49
  · exact clear_50
  · exact clear_51
  · exact clear_52
  · exact clear_53
  · exact clear_54
  · exact clear_55
  · exact clear_56
  · exact clear_57
  · exact clear_58
  · exact clear_59
  · exact clear_60
  · exact clear_61
  · exact clear_62
  · exact clear_63
  · exact clear_64
  · exact clear_65
  · exact clear_66
  · exact clear_67
  · exact clear_68
  · exact clear_69
  · exact clear_70
  · exact clear_71
  · exact clear_72
  · exact clear_73
  · exact clear_74
  · exact clear_75
  · exact clear_76
  · exact clear_77
  · exact clear_78
  · exact clear_79
  · exact clear_80
  · exact clear_81
  · exact clear_82
  · exact clear_83
  · exact clear_84
  · exact clear_85
  · exact clear_86
  · exact clear_87
  · exact clear_88
  · exact clear_89
  · exact clear_90
  · exact clear_91
  · exact clear_92
  · exact clear_93
  · exact clear_94
  · exact clear_95
  · exact clear_96
  · exact clear_97
  · exact clear_98
  · exact clear_99
  · exact clear_100
  · exact clear_101
  · exact clear_102
  · exact clear_103
  · exact clear_104
  · exact clear_105
  · exact clear_106
  · exact clear_107
  · exact clear_108
  · exact clear_109
  · exact clear_110
  · exact clear_111
  · exact clear_112
  · exact clear_113
  · exact clear_114
  · exact clear_115
  · exact clear_116
  · exact clear_117
  · exact clear_118
  · exact clear_119
  · exact clear_120
  · exact clear_121
  · exact clear_122
  · exact clear_123
  · exact clear_124
  · exact clear_125
  · exact clear_126
  · exact clear_127
  · exact clear_128
  · exact clear_129
  · exact clear_130
  · exact clear_131
  · exact clear_132
  · exact clear_133
  · exact clear_134
  · exact clear_135
  · exact clear_136
  · exact clear_137
  · exact clear_138
  · exact clear_139
  · exact clear_140
  · exact clear_141
  · exact clear_142
  · exact clear_143
  · exact clear_144
  · exact clear_145
  · exact clear_146
  · exact clear_147
  · exact clear_148
  · exact clear_149
  · exact clear_150
  · exact clear_151
  · exact clear_152
  · exact clear_153
  · exact clear_154
  · exact clear_155
  · exact clear_156
  · exact clear_157
  · exact clear_158
  · exact clear_159
  · exact clear_160
  · exact clear_161
  · exact clear_162
  · exact clear_163
  · exact clear_164
  · exact clear_165
  · exact clear_166
  · exact clear_167
  · exact clear_168
  · exact clear_169
  · exact clear_170
  · exact clear_171
  · exact clear_172
  · exact clear_173
  · exact clear_174
  · exact clear_175
  · exact clear_176
  · exact clear_177
  · exact clear_178
  · exact clear_179
  · exact clear_180
  · exact clear_181
  · exact clear_182
  · exact clear_183
  · exact clear_184
  · exact clear_185
  · exact clear_186
  · exact clear_187
  · exact clear_188
  · exact clear_189
  · exact clear_190
  · exact clear_191
  · exact clear_192
  · exact clear_193
  · exact clear_194
  · exact clear_195
  · exact clear_196
  · exact clear_197
  · exact clear_198
  · exact clear_199
  · exact clear_200
  · exact clear_201
  · exact clear_202
  · exact clear_203
  · exact clear_204
  · exact clear_205
  · exact clear_206
  · exact clear_207
  · exact clear_208
  · exact clear_209
  · exact clear_210
  · exact clear_211
  · exact clear_212
  · exact clear_213
  · exact clear_214
  · exact clear_215
  · exact clear_216
  · exact clear_217
  · exact clear_218
  · exact clear_219
  · exact clear_220
  · exact clear_221
  · exact clear_222
  · exact clear_223
  · exact clear_224
  · exact clear_225
  · exact clear_226
  · exact clear_227
  · exact clear_228
  · exact clear_229
  · exact clear_230
  · exact clear_231
  · exact clear_232
  · exact clear_233
  · exact clear_234
  · exact clear_235
  · exact clear_236
  · exact clear_237
  · exact clear_238
  · exact clear_239
  · exact clear_240
  · exact clear_241
  · exact clear_242
  · exact clear_243
  · exact clear_244
  · exact clear_245
  · exact clear_246
  · exact clear_247
  · exact clear_248
  · exact clear_249
  · exact clear_250
  · exact clear_251
  · exact clear_252
  · exact clear_253
  · exact clear_254
  · exact clear_255
  · exact clear_256
  · exact clear_257
  · exact clear_258
  · exact clear_259
  · exact clear_260
  · exact clear_261
  · exact clear_262
  · exact clear_263
  · exact clear_264
  · exact clear_265
  · exact clear_266
  · exact clear_267
  · exact clear_268
  · exact clear_269
  · exact clear_270
  · exact clear_271
  · exact clear_272
  · exact clear_273
  · exact clear_274
  · exact clear_275
  · exact clear_276
  · exact clear_277
  · exact clear_278
  · exact clear_279
  · exact clear_280
  · exact clear_281
  · exact clear_282
  · exact clear_283
  · exact clear_284
  · exact clear_285
  · exact clear_286
  · exact clear_287
  · exact clear_288
  · exact clear_289
  · exact clear_290
  · exact clear_291
  · exact clear_292
  · exact clear_293
  · exact clear_294

private theorem canonical_hit_false {r : RequestRay}
    (mem : r ∈ paperRequests) : hit r = false := by
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with ini | rest
  · cases e : hit r with
    | false => rfl
    | true =>
      have h := List.any_eq_true.mpr ⟨r,ini,e⟩
      rw [initial_clear] at h
      contradiction
  · obtain ⟨c,mc,mr⟩ := List.mem_flatMap.mp rest
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mc
    have small : i < 295 := by simpa only [chunk_count] using hi
    have h := every_chunk_clear ⟨i,small⟩
    change (decodeChunk (chunks[i]!)).any hit = false at h
    rw [getElem!_pos chunks i hi,eq] at h
    cases e : hit r with
    | false => rfl
    | true =>
      have he := List.any_eq_true.mpr ⟨r,mr,e⟩
      rw [h] at he
      contradiction

theorem witness_not_pruned_sparse : ¬ S' witnessB := by
  intro h
  change sparse Nat.size prunedRequests witnessB = true at h
  obtain ⟨r,mem,live⟩ := List.any_eq_true.mp h
  change r ∈ paperRequests.filter (fun r => !covered r) at mem
  obtain ⟨raw,keep⟩ := List.mem_filter.mp mem
  have hhit : hit r = true := by
    exact Bool.and_eq_true.mpr ⟨keep,live⟩
  rw [canonical_hit_false raw] at hhit
  contradiction

private theorem witness_mem : witnessRay ∈ paperRequests := by
  let c := chunks[281]!
  have hi : 281 < chunks.length := by rw [chunk_count]; decide
  have mc : c ∈ chunks := by
    apply List.mem_iff_getElem.mpr
    refine ⟨281,hi,?_⟩
    dsimp [c]
    rw [getElem!_pos chunks 281 hi]
  have mr : witnessRay ∈ decodeChunk c := by
    dsimp [c]
    decide +kernel
  change witnessRay ∈ initialRequests ++ chunks.flatMap decodeChunk
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mc,mr⟩)

theorem witness_old_sparse : S witnessB := by
  have eq : parent witnessRay 0 = witnessB := by decide
  unfold S
  rw [← eq]
  exact sparse_of_request witness_mem (t := 0) (by decide) (by decide) (by decide +kernel)

theorem strict_sparse_witness : S witnessB ∧ ¬ S' witnessB :=
  ⟨witness_old_sparse,witness_not_pruned_sparse⟩

#print axioms witness_not_pruned_sparse
#print axioms witness_old_sparse
#print axioms strict_sparse_witness

end CollatzConjecture.ChartPrunedSourceRule
