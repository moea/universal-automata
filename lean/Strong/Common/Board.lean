import Universal.Grid
namespace CA.Board
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedVariables false
abbrev Env := Nat → Bool
def gate (a b : Bool) := b && !a

def id_p1 : Nat := 2
def id_p2 : Nat := 3
def id_armed : Nat := 4
def id_stopped : Nat := 5
def id_q0 : Nat := 6
def id_q1 : Nat := 7
def id_q2 : Nat := 8
def id_q3 : Nat := 9
def id_bit : Nat := 10
def id_dest2 : Nat := 11
def id_right : Nat := 12
def id_wait : Nat := 13
def id_run : Nat := 14
def id_flush : Nat := 15
def id_tail : Nat := 16
def id_pad : Nat := 17
def id_x : Nat := 18
def id_w : Nat := 19
def id_initV_0 : Nat := 20
def id_initV_1 : Nat := 21
def id_initV_2 : Nat := 22
def id_outaV_0 : Nat := 23
def id_outaV_1 : Nat := 24
def id_outbV_0 : Nat := 25
def id_outbV_1 : Nat := 26
def id_initE_0 : Nat := 27
def id_initE_1 : Nat := 28
def id_initE_2 : Nat := 29
def id_outaE_0 : Nat := 30
def id_outaE_1 : Nat := 31
def id_outbE_0 : Nat := 32
def id_outbE_1 : Nat := 33
def id_initL_0 : Nat := 34
def id_initL_1 : Nat := 35
def id_initL_2 : Nat := 36
def id_outaL_0 : Nat := 37
def id_outaL_1 : Nat := 38
def id_outbL_0 : Nat := 39
def id_outbL_1 : Nat := 40
def id_initR_0 : Nat := 41
def id_initR_1 : Nat := 42
def id_initR_2 : Nat := 43
def id_outaR_0 : Nat := 44
def id_outaR_1 : Nat := 45
def id_outbR_0 : Nat := 46
def id_outbR_1 : Nat := 47
def id_first : Nat := 48
def id_clockReturn : Nat := 49
def id_init0 : Nat := 50
def id_init1 : Nat := 51
def id_init2 : Nat := 52
def id_init3 : Nat := 53
def id_aV : Nat := 54
def id_bV : Nat := 55
def id_aE : Nat := 56
def id_bE : Nat := 57
def id_aL : Nat := 58
def id_bL : Nat := 59
def id_aR : Nat := 60
def id_bR : Nat := 61
def id_head : Nat := 62
def id_loadV : Nat := 63
def id_loadE : Nat := 64
def id_loadL : Nat := 65
def id_loadR : Nat := 66
def v0 (e : Env) := gate (e 2) true
def v1 (e : Env) := gate (v0 e) true
def v2 (e : Env) := gate (e 3) true
def v3 (e : Env) := gate (v1 e) (v2 e)
def v4 (e : Env) := gate (v3 e) true
def v5 (e : Env) := gate (v4 e) true
def v6 (e : Env) := gate (e 4) true
def v7 (e : Env) := gate (v6 e) true
def v8 (e : Env) := gate (e 48) true
def v9 (e : Env) := gate (v7 e) (v8 e)
def v10 (e : Env) := gate (v9 e) true
def v11 (e : Env) := gate (e 5) true
def v12 (e : Env) := gate (e 49) true
def v13 (e : Env) := gate (v11 e) true
def v14 (e : Env) := gate (v13 e) (v7 e)
def v15 (e : Env) := gate (v12 e) true
def v16 (e : Env) := gate (v15 e) (v14 e)
def v17 (e : Env) := gate (e 10) true
def v18 (e : Env) := gate (e 6) true
def v19 (e : Env) := gate (e 7) true
def v20 (e : Env) := gate (e 8) true
def v21 (e : Env) := gate (e 9) true
def v22 (e : Env) := gate (v18 e) true
def v23 (e : Env) := gate (v22 e) true
def v24 (e : Env) := gate (v19 e) true
def v25 (e : Env) := gate (v24 e) (v23 e)
def v26 (e : Env) := gate (v20 e) true
def v27 (e : Env) := gate (v26 e) (v25 e)
def v28 (e : Env) := gate (v21 e) true
def v29 (e : Env) := gate (v28 e) (v27 e)
def v30 (e : Env) := gate (v16 e) true
def v31 (e : Env) := gate (v30 e) true
def v32 (e : Env) := gate (v17 e) true
def v33 (e : Env) := gate (v32 e) (v31 e)
def v34 (e : Env) := gate (v29 e) true
def v35 (e : Env) := gate (v34 e) (v33 e)
def v36 (e : Env) := gate (v24 e) (v22 e)
def v37 (e : Env) := gate (v26 e) (v36 e)
def v38 (e : Env) := gate (v28 e) (v37 e)
def v39 (e : Env) := gate (v38 e) true
def v40 (e : Env) := gate (v39 e) (v33 e)
def v41 (e : Env) := gate (v19 e) (v23 e)
def v42 (e : Env) := gate (v26 e) (v41 e)
def v43 (e : Env) := gate (v28 e) (v42 e)
def v44 (e : Env) := gate (v43 e) true
def v45 (e : Env) := gate (v44 e) (v33 e)
def v46 (e : Env) := gate (v19 e) (v22 e)
def v47 (e : Env) := gate (v26 e) (v46 e)
def v48 (e : Env) := gate (v28 e) (v47 e)
def v49 (e : Env) := gate (v48 e) true
def v50 (e : Env) := gate (v49 e) (v33 e)
def v51 (e : Env) := gate (v20 e) (v25 e)
def v52 (e : Env) := gate (v28 e) (v51 e)
def v53 (e : Env) := gate (v52 e) true
def v54 (e : Env) := gate (v53 e) (v33 e)
def v55 (e : Env) := gate (v20 e) (v36 e)
def v56 (e : Env) := gate (v28 e) (v55 e)
def v57 (e : Env) := gate (v56 e) true
def v58 (e : Env) := gate (v57 e) (v33 e)
def v59 (e : Env) := gate (v20 e) (v41 e)
def v60 (e : Env) := gate (v28 e) (v59 e)
def v61 (e : Env) := gate (v60 e) true
def v62 (e : Env) := gate (v61 e) (v33 e)
def v63 (e : Env) := gate (v20 e) (v46 e)
def v64 (e : Env) := gate (v28 e) (v63 e)
def v65 (e : Env) := gate (v64 e) true
def v66 (e : Env) := gate (v65 e) (v33 e)
def v67 (e : Env) := gate (v21 e) (v27 e)
def v68 (e : Env) := gate (v67 e) true
def v69 (e : Env) := gate (v68 e) (v33 e)
def v70 (e : Env) := gate (v21 e) (v37 e)
def v71 (e : Env) := gate (v70 e) true
def v72 (e : Env) := gate (v71 e) (v33 e)
def v73 (e : Env) := gate (v21 e) (v42 e)
def v74 (e : Env) := gate (v73 e) true
def v75 (e : Env) := gate (v74 e) (v33 e)
def v76 (e : Env) := gate (v21 e) (v47 e)
def v77 (e : Env) := gate (v76 e) true
def v78 (e : Env) := gate (v77 e) (v33 e)
def v79 (e : Env) := gate (v21 e) (v51 e)
def v80 (e : Env) := gate (v79 e) true
def v81 (e : Env) := gate (v80 e) (v33 e)
def v82 (e : Env) := gate (v21 e) (v55 e)
def v83 (e : Env) := gate (v82 e) true
def v84 (e : Env) := gate (v83 e) (v33 e)
def v85 (e : Env) := gate (v21 e) (v59 e)
def v86 (e : Env) := gate (v85 e) true
def v87 (e : Env) := gate (v86 e) (v33 e)
def v88 (e : Env) := gate (v17 e) (v31 e)
def v89 (e : Env) := gate (v34 e) (v88 e)
def v90 (e : Env) := gate (v39 e) (v88 e)
def v91 (e : Env) := gate (v44 e) (v88 e)
def v92 (e : Env) := gate (v49 e) (v88 e)
def v93 (e : Env) := gate (v53 e) (v88 e)
def v94 (e : Env) := gate (v57 e) (v88 e)
def v95 (e : Env) := gate (v61 e) (v88 e)
def v96 (e : Env) := gate (v65 e) (v88 e)
def v97 (e : Env) := gate (v68 e) (v88 e)
def v98 (e : Env) := gate (v71 e) (v88 e)
def v99 (e : Env) := gate (v74 e) (v88 e)
def v100 (e : Env) := gate (v77 e) (v88 e)
def v101 (e : Env) := gate (v80 e) (v88 e)
def v102 (e : Env) := gate (v83 e) (v88 e)
def v103 (e : Env) := gate (v86 e) (v88 e)
def v104 (e : Env) := gate (v98 e) true
def v105 (e : Env) := gate (v13 e) (v104 e)
def v106 (e : Env) := gate (v105 e) true
def v107 (e : Env) := gate (v98 e) (v16 e)
def v108 (e : Env) := gate (v8 e) true
def v109 (e : Env) := gate (v107 e) true
def v110 (e : Env) := gate (v108 e) (v109 e)
def v111 (e : Env) := gate (v110 e) true
def v112 (e : Env) := gate (v35 e) true
def v113 (e : Env) := gate (v112 e) true
def v114 (e : Env) := gate (v50 e) true
def v115 (e : Env) := gate (v113 e) (v114 e)
def v116 (e : Env) := gate (v115 e) true
def v117 (e : Env) := gate (v58 e) true
def v118 (e : Env) := gate (v116 e) (v117 e)
def v119 (e : Env) := gate (v118 e) true
def v120 (e : Env) := gate (v62 e) true
def v121 (e : Env) := gate (v119 e) (v120 e)
def v122 (e : Env) := gate (v121 e) true
def v123 (e : Env) := gate (v75 e) true
def v124 (e : Env) := gate (v122 e) (v123 e)
def v125 (e : Env) := gate (v124 e) true
def v126 (e : Env) := gate (v81 e) true
def v127 (e : Env) := gate (v125 e) (v126 e)
def v128 (e : Env) := gate (v127 e) true
def v129 (e : Env) := gate (v87 e) true
def v130 (e : Env) := gate (v128 e) (v129 e)
def v131 (e : Env) := gate (v130 e) true
def v132 (e : Env) := gate (v93 e) true
def v133 (e : Env) := gate (v131 e) (v132 e)
def v134 (e : Env) := gate (v133 e) true
def v135 (e : Env) := gate (v94 e) true
def v136 (e : Env) := gate (v134 e) (v135 e)
def v137 (e : Env) := gate (v136 e) true
def v138 (e : Env) := gate (v97 e) true
def v139 (e : Env) := gate (v137 e) (v138 e)
def v140 (e : Env) := gate (v139 e) true
def v141 (e : Env) := gate (v99 e) true
def v142 (e : Env) := gate (v140 e) (v141 e)
def v143 (e : Env) := gate (v142 e) true
def v144 (e : Env) := gate (v100 e) true
def v145 (e : Env) := gate (v143 e) (v144 e)
def v146 (e : Env) := gate (v145 e) true
def v147 (e : Env) := gate (v101 e) true
def v148 (e : Env) := gate (v146 e) (v147 e)
def v149 (e : Env) := gate (v148 e) true
def v150 (e : Env) := gate (v103 e) true
def v151 (e : Env) := gate (v149 e) (v150 e)
def v152 (e : Env) := gate (v151 e) true
def v153 (e : Env) := gate (e 50) true
def v154 (e : Env) := gate (v153 e) (v108 e)
def v155 (e : Env) := gate (e 48) (v152 e)
def v156 (e : Env) := gate (v154 e) true
def v157 (e : Env) := gate (v156 e) true
def v158 (e : Env) := gate (v155 e) true
def v159 (e : Env) := gate (v157 e) (v158 e)
def v160 (e : Env) := gate (v159 e) true
def v161 (e : Env) := gate (v111 e) true
def v162 (e : Env) := gate (v161 e) true
def v163 (e : Env) := gate (v160 e) true
def v164 (e : Env) := gate (v163 e) (v162 e)
def v165 (e : Env) := gate (v111 e) (e 6)
def v166 (e : Env) := gate (v164 e) true
def v167 (e : Env) := gate (v166 e) true
def v168 (e : Env) := gate (v165 e) true
def v169 (e : Env) := gate (v167 e) (v168 e)
def v170 (e : Env) := gate (v169 e) true
def v171 (e : Env) := gate (v40 e) true
def v172 (e : Env) := gate (v171 e) true
def v173 (e : Env) := gate (v45 e) true
def v174 (e : Env) := gate (v172 e) (v173 e)
def v175 (e : Env) := gate (v174 e) true
def v176 (e : Env) := gate (v175 e) (v117 e)
def v177 (e : Env) := gate (v176 e) true
def v178 (e : Env) := gate (v177 e) (v120 e)
def v179 (e : Env) := gate (v178 e) true
def v180 (e : Env) := gate (v72 e) true
def v181 (e : Env) := gate (v179 e) (v180 e)
def v182 (e : Env) := gate (v181 e) true
def v183 (e : Env) := gate (v182 e) (v123 e)
def v184 (e : Env) := gate (v183 e) true
def v185 (e : Env) := gate (v84 e) true
def v186 (e : Env) := gate (v184 e) (v185 e)
def v187 (e : Env) := gate (v186 e) true
def v188 (e : Env) := gate (v187 e) (v132 e)
def v189 (e : Env) := gate (v188 e) true
def v190 (e : Env) := gate (v189 e) (v135 e)
def v191 (e : Env) := gate (v190 e) true
def v192 (e : Env) := gate (v95 e) true
def v193 (e : Env) := gate (v191 e) (v192 e)
def v194 (e : Env) := gate (v193 e) true
def v195 (e : Env) := gate (v96 e) true
def v196 (e : Env) := gate (v194 e) (v195 e)
def v197 (e : Env) := gate (v196 e) true
def v198 (e : Env) := gate (v197 e) (v144 e)
def v199 (e : Env) := gate (v198 e) true
def v200 (e : Env) := gate (v199 e) (v147 e)
def v201 (e : Env) := gate (v200 e) true
def v202 (e : Env) := gate (v102 e) true
def v203 (e : Env) := gate (v201 e) (v202 e)
def v204 (e : Env) := gate (v203 e) true
def v205 (e : Env) := gate (e 51) true
def v206 (e : Env) := gate (v205 e) (v108 e)
def v207 (e : Env) := gate (e 48) (v204 e)
def v208 (e : Env) := gate (v206 e) true
def v209 (e : Env) := gate (v208 e) true
def v210 (e : Env) := gate (v207 e) true
def v211 (e : Env) := gate (v209 e) (v210 e)
def v212 (e : Env) := gate (v211 e) true
def v213 (e : Env) := gate (v212 e) true
def v214 (e : Env) := gate (v213 e) (v162 e)
def v215 (e : Env) := gate (v111 e) (e 7)
def v216 (e : Env) := gate (v214 e) true
def v217 (e : Env) := gate (v216 e) true
def v218 (e : Env) := gate (v215 e) true
def v219 (e : Env) := gate (v217 e) (v218 e)
def v220 (e : Env) := gate (v219 e) true
def v221 (e : Env) := gate (v173 e) true
def v222 (e : Env) := gate (v221 e) (v114 e)
def v223 (e : Env) := gate (v222 e) true
def v224 (e : Env) := gate (v223 e) (v120 e)
def v225 (e : Env) := gate (v224 e) true
def v226 (e : Env) := gate (v78 e) true
def v227 (e : Env) := gate (v225 e) (v226 e)
def v228 (e : Env) := gate (v227 e) true
def v229 (e : Env) := gate (v228 e) (v129 e)
def v230 (e : Env) := gate (v229 e) true
def v231 (e : Env) := gate (v91 e) true
def v232 (e : Env) := gate (v230 e) (v231 e)
def v233 (e : Env) := gate (v232 e) true
def v234 (e : Env) := gate (v92 e) true
def v235 (e : Env) := gate (v233 e) (v234 e)
def v236 (e : Env) := gate (v235 e) true
def v237 (e : Env) := gate (v236 e) (v192 e)
def v238 (e : Env) := gate (v237 e) true
def v239 (e : Env) := gate (v238 e) (v195 e)
def v240 (e : Env) := gate (v239 e) true
def v241 (e : Env) := gate (v240 e) (v141 e)
def v242 (e : Env) := gate (v241 e) true
def v243 (e : Env) := gate (v242 e) (v202 e)
def v244 (e : Env) := gate (v243 e) true
def v245 (e : Env) := gate (v244 e) (v150 e)
def v246 (e : Env) := gate (v245 e) true
def v247 (e : Env) := gate (e 52) true
def v248 (e : Env) := gate (v247 e) (v108 e)
def v249 (e : Env) := gate (e 48) (v246 e)
def v250 (e : Env) := gate (v248 e) true
def v251 (e : Env) := gate (v250 e) true
def v252 (e : Env) := gate (v249 e) true
def v253 (e : Env) := gate (v251 e) (v252 e)
def v254 (e : Env) := gate (v253 e) true
def v255 (e : Env) := gate (v254 e) true
def v256 (e : Env) := gate (v255 e) (v162 e)
def v257 (e : Env) := gate (v111 e) (e 8)
def v258 (e : Env) := gate (v256 e) true
def v259 (e : Env) := gate (v258 e) true
def v260 (e : Env) := gate (v257 e) true
def v261 (e : Env) := gate (v259 e) (v260 e)
def v262 (e : Env) := gate (v261 e) true
def v263 (e : Env) := gate (v66 e) true
def v264 (e : Env) := gate (v263 e) true
def v265 (e : Env) := gate (v264 e) (v180 e)
def v266 (e : Env) := gate (v265 e) true
def v267 (e : Env) := gate (v266 e) (v123 e)
def v268 (e : Env) := gate (v267 e) true
def v269 (e : Env) := gate (v268 e) (v226 e)
def v270 (e : Env) := gate (v269 e) true
def v271 (e : Env) := gate (v270 e) (v129 e)
def v272 (e : Env) := gate (v271 e) true
def v273 (e : Env) := gate (v272 e) (v138 e)
def v274 (e : Env) := gate (v273 e) true
def v275 (e : Env) := gate (v274 e) (v141 e)
def v276 (e : Env) := gate (v275 e) true
def v277 (e : Env) := gate (v276 e) (v144 e)
def v278 (e : Env) := gate (v277 e) true
def v279 (e : Env) := gate (v278 e) (v147 e)
def v280 (e : Env) := gate (v279 e) true
def v281 (e : Env) := gate (v280 e) (v202 e)
def v282 (e : Env) := gate (v281 e) true
def v283 (e : Env) := gate (v282 e) (v150 e)
def v284 (e : Env) := gate (v283 e) true
def v285 (e : Env) := gate (e 53) true
def v286 (e : Env) := gate (v285 e) (v108 e)
def v287 (e : Env) := gate (e 48) (v284 e)
def v288 (e : Env) := gate (v286 e) true
def v289 (e : Env) := gate (v288 e) true
def v290 (e : Env) := gate (v287 e) true
def v291 (e : Env) := gate (v289 e) (v290 e)
def v292 (e : Env) := gate (v291 e) true
def v293 (e : Env) := gate (v292 e) true
def v294 (e : Env) := gate (v293 e) (v162 e)
def v295 (e : Env) := gate (v111 e) (e 9)
def v296 (e : Env) := gate (v294 e) true
def v297 (e : Env) := gate (v296 e) true
def v298 (e : Env) := gate (v295 e) true
def v299 (e : Env) := gate (v297 e) (v298 e)
def v300 (e : Env) := gate (v299 e) true
def v301 (e : Env) := gate (v109 e) true
def v302 (e : Env) := gate (v2 e) (v301 e)
def v303 (e : Env) := gate (v107 e) (e 11)
def v304 (e : Env) := gate (v302 e) true
def v305 (e : Env) := gate (v304 e) true
def v306 (e : Env) := gate (v303 e) true
def v307 (e : Env) := gate (v305 e) (v306 e)
def v308 (e : Env) := gate (v307 e) true
def v309 (e : Env) := gate (v113 e) (v171 e)
def v310 (e : Env) := gate (v309 e) true
def v311 (e : Env) := gate (v54 e) true
def v312 (e : Env) := gate (v310 e) (v311 e)
def v313 (e : Env) := gate (v312 e) true
def v314 (e : Env) := gate (v69 e) true
def v315 (e : Env) := gate (v313 e) (v314 e)
def v316 (e : Env) := gate (v315 e) true
def v317 (e : Env) := gate (v316 e) (v123 e)
def v318 (e : Env) := gate (v317 e) true
def v319 (e : Env) := gate (v318 e) (v226 e)
def v320 (e : Env) := gate (v319 e) true
def v321 (e : Env) := gate (v320 e) (v129 e)
def v322 (e : Env) := gate (v321 e) true
def v323 (e : Env) := gate (v89 e) true
def v324 (e : Env) := gate (v322 e) (v323 e)
def v325 (e : Env) := gate (v324 e) true
def v326 (e : Env) := gate (v90 e) true
def v327 (e : Env) := gate (v325 e) (v326 e)
def v328 (e : Env) := gate (v327 e) true
def v329 (e : Env) := gate (v328 e) (v141 e)
def v330 (e : Env) := gate (v329 e) true
def v331 (e : Env) := gate (v330 e) (v144 e)
def v332 (e : Env) := gate (v331 e) true
def v333 (e : Env) := gate (v332 e) (v147 e)
def v334 (e : Env) := gate (v333 e) true
def v335 (e : Env) := gate (v334 e) (v202 e)
def v336 (e : Env) := gate (v335 e) true
def v337 (e : Env) := gate (v336 e) (v150 e)
def v338 (e : Env) := gate (v337 e) true
def v339 (e : Env) := gate (v338 e) true
def v340 (e : Env) := gate (v339 e) (v301 e)
def v341 (e : Env) := gate (v107 e) (e 12)
def v342 (e : Env) := gate (v340 e) true
def v343 (e : Env) := gate (v342 e) true
def v344 (e : Env) := gate (v341 e) true
def v345 (e : Env) := gate (v343 e) (v344 e)
def v346 (e : Env) := gate (v345 e) true
def v347 (e : Env) := gate (e 11) true
def v348 (e : Env) := gate (v347 e) true
def v349 (e : Env) := gate (v2 e) (v348 e)
def v350 (e : Env) := gate (e 11) (e 2)
def v351 (e : Env) := gate (v349 e) true
def v352 (e : Env) := gate (v351 e) true
def v353 (e : Env) := gate (v350 e) true
def v354 (e : Env) := gate (v352 e) (v353 e)
def v355 (e : Env) := gate (v354 e) true
def v356 (e : Env) := gate (v31 e) (v14 e)
def v357 (e : Env) := gate (v355 e) true
def v358 (e : Env) := gate (v357 e) (v356 e)
def v359 (e : Env) := gate (e 54) true
def v360 (e : Env) := gate (v359 e) (v348 e)
def v361 (e : Env) := gate (e 11) (e 55)
def v362 (e : Env) := gate (v360 e) true
def v363 (e : Env) := gate (v362 e) true
def v364 (e : Env) := gate (v361 e) true
def v365 (e : Env) := gate (v363 e) (v364 e)
def v366 (e : Env) := gate (v365 e) true
def v367 (e : Env) := gate (v366 e) true
def v368 (e : Env) := gate (e 56) true
def v369 (e : Env) := gate (v368 e) (v348 e)
def v370 (e : Env) := gate (e 11) (e 57)
def v371 (e : Env) := gate (v369 e) true
def v372 (e : Env) := gate (v371 e) true
def v373 (e : Env) := gate (v370 e) true
def v374 (e : Env) := gate (v372 e) (v373 e)
def v375 (e : Env) := gate (v374 e) true
def v376 (e : Env) := gate (v375 e) true
def v377 (e : Env) := gate (e 58) true
def v378 (e : Env) := gate (v377 e) (v348 e)
def v379 (e : Env) := gate (e 11) (e 59)
def v380 (e : Env) := gate (v378 e) true
def v381 (e : Env) := gate (v380 e) true
def v382 (e : Env) := gate (v379 e) true
def v383 (e : Env) := gate (v381 e) (v382 e)
def v384 (e : Env) := gate (v383 e) true
def v385 (e : Env) := gate (v384 e) true
def v386 (e : Env) := gate (e 60) true
def v387 (e : Env) := gate (v386 e) (v348 e)
def v388 (e : Env) := gate (e 11) (e 61)
def v389 (e : Env) := gate (v387 e) true
def v390 (e : Env) := gate (v389 e) true
def v391 (e : Env) := gate (v388 e) true
def v392 (e : Env) := gate (v390 e) (v391 e)
def v393 (e : Env) := gate (v392 e) true
def v394 (e : Env) := gate (v393 e) true
def v395 (e : Env) := gate (e 13) true
def v396 (e : Env) := gate (v395 e) true
def v397 (e : Env) := gate (e 14) true
def v398 (e : Env) := gate (v396 e) (v397 e)
def v399 (e : Env) := gate (v398 e) true
def v400 (e : Env) := gate (v358 e) true
def v401 (e : Env) := gate (v400 e) true
def v402 (e : Env) := gate (v367 e) true
def v403 (e : Env) := gate (v402 e) (v401 e)
def v404 (e : Env) := gate (v399 e) true
def v405 (e : Env) := gate (v404 e) (v403 e)
def v406 (e : Env) := gate (v405 e) true
def v407 (e : Env) := gate (v406 e) (v396 e)
def v408 (e : Env) := gate (v407 e) true
def v409 (e : Env) := gate (v108 e) (v408 e)
def v410 (e : Env) := gate (v409 e) true
def v411 (e : Env) := gate (e 12) true
def v412 (e : Env) := gate (v411 e) true
def v413 (e : Env) := gate (v394 e) true
def v414 (e : Env) := gate (v413 e) (v412 e)
def v415 (e : Env) := gate (e 12) (v385 e)
def v416 (e : Env) := gate (v414 e) true
def v417 (e : Env) := gate (v416 e) true
def v418 (e : Env) := gate (v415 e) true
def v419 (e : Env) := gate (v417 e) (v418 e)
def v420 (e : Env) := gate (v419 e) true
def v421 (e : Env) := gate (e 62) true
def v422 (e : Env) := gate (v421 e) (v108 e)
def v423 (e : Env) := gate (e 48) (v420 e)
def v424 (e : Env) := gate (v422 e) true
def v425 (e : Env) := gate (v424 e) true
def v426 (e : Env) := gate (v423 e) true
def v427 (e : Env) := gate (v425 e) (v426 e)
def v428 (e : Env) := gate (v427 e) true
def v429 (e : Env) := gate (v410 e) true
def v430 (e : Env) := gate (v429 e) true
def v431 (e : Env) := gate (v428 e) true
def v432 (e : Env) := gate (v431 e) (v430 e)
def v433 (e : Env) := gate (v410 e) (e 10)
def v434 (e : Env) := gate (v432 e) true
def v435 (e : Env) := gate (v434 e) true
def v436 (e : Env) := gate (v433 e) true
def v437 (e : Env) := gate (v435 e) (v436 e)
def v438 (e : Env) := gate (v437 e) true
def v439 (e : Env) := gate (v405 e) (e 13)
def v440 (e : Env) := gate (v439 e) true
def v441 (e : Env) := gate (v301 e) (v440 e)
def v442 (e : Env) := gate (v441 e) true
def v443 (e : Env) := gate (v405 e) (e 14)
def v444 (e : Env) := gate (v376 e) (v405 e)
def v445 (e : Env) := gate (v443 e) true
def v446 (e : Env) := gate (v445 e) true
def v447 (e : Env) := gate (v444 e) true
def v448 (e : Env) := gate (v446 e) (v447 e)
def v449 (e : Env) := gate (v448 e) true
def v450 (e : Env) := gate (v358 e) (e 15)
def v451 (e : Env) := gate (v406 e) true
def v452 (e : Env) := gate (v376 e) true
def v453 (e : Env) := gate (v452 e) (v451 e)
def v454 (e : Env) := gate (v450 e) true
def v455 (e : Env) := gate (v454 e) true
def v456 (e : Env) := gate (v453 e) true
def v457 (e : Env) := gate (v455 e) (v456 e)
def v458 (e : Env) := gate (v457 e) true
def v459 (e : Env) := gate (e 15) true
def v460 (e : Env) := gate (v459 e) (v401 e)
def v461 (e : Env) := gate (v358 e) (e 16)
def v462 (e : Env) := gate (v460 e) true
def v463 (e : Env) := gate (v462 e) true
def v464 (e : Env) := gate (v461 e) true
def v465 (e : Env) := gate (v463 e) (v464 e)
def v466 (e : Env) := gate (v465 e) true
def v467 (e : Env) := gate (e 16) true
def v468 (e : Env) := gate (v467 e) (v401 e)
def v469 (e : Env) := gate (v358 e) (e 17)
def v470 (e : Env) := gate (v468 e) true
def v471 (e : Env) := gate (v470 e) true
def v472 (e : Env) := gate (v469 e) true
def v473 (e : Env) := gate (v471 e) (v472 e)
def v474 (e : Env) := gate (v473 e) true
def v475 (e : Env) := gate (v385 e) true
def v476 (e : Env) := gate (v475 e) (v412 e)
def v477 (e : Env) := gate (e 12) (v394 e)
def v478 (e : Env) := gate (v476 e) true
def v479 (e : Env) := gate (v478 e) true
def v480 (e : Env) := gate (v477 e) true
def v481 (e : Env) := gate (v479 e) (v480 e)
def v482 (e : Env) := gate (v481 e) true
def v483 (e : Env) := gate (v482 e) true
def v484 (e : Env) := gate (v483 e) (v451 e)
def v485 (e : Env) := gate (v405 e) (e 18)
def v486 (e : Env) := gate (v484 e) true
def v487 (e : Env) := gate (v486 e) true
def v488 (e : Env) := gate (v485 e) true
def v489 (e : Env) := gate (v487 e) (v488 e)
def v490 (e : Env) := gate (v489 e) true
def v491 (e : Env) := gate (v397 e) true
def v492 (e : Env) := gate (v491 e) (v459 e)
def v493 (e : Env) := gate (v492 e) true
def v494 (e : Env) := gate (v493 e) true
def v495 (e : Env) := gate (v494 e) (v401 e)
def v496 (e : Env) := gate (v495 e) true
def v497 (e : Env) := gate (v301 e) (v496 e)
def v498 (e : Env) := gate (v497 e) true
def v499 (e : Env) := gate (v172 e) (v311 e)
def v500 (e : Env) := gate (v499 e) true
def v501 (e : Env) := gate (v500 e) (v117 e)
def v502 (e : Env) := gate (v501 e) true
def v503 (e : Env) := gate (v502 e) (v263 e)
def v504 (e : Env) := gate (v503 e) true
def v505 (e : Env) := gate (v504 e) (v180 e)
def v506 (e : Env) := gate (v505 e) true
def v507 (e : Env) := gate (v506 e) (v323 e)
def v508 (e : Env) := gate (v507 e) true
def v509 (e : Env) := gate (v508 e) (v326 e)
def v510 (e : Env) := gate (v509 e) true
def v511 (e : Env) := gate (v510 e) (v234 e)
def v512 (e : Env) := gate (v511 e) true
def v513 (e : Env) := gate (v512 e) (v132 e)
def v514 (e : Env) := gate (v513 e) true
def v515 (e : Env) := gate (v514 e) (v135 e)
def v516 (e : Env) := gate (v515 e) true
def v517 (e : Env) := gate (v516 e) (v192 e)
def v518 (e : Env) := gate (v517 e) true
def v519 (e : Env) := gate (v518 e) (v195 e)
def v520 (e : Env) := gate (v519 e) true
def v521 (e : Env) := gate (v520 e) (v138 e)
def v522 (e : Env) := gate (v521 e) true
def v523 (e : Env) := gate (v522 e) (v141 e)
def v524 (e : Env) := gate (v523 e) true
def v525 (e : Env) := gate (v524 e) (v144 e)
def v526 (e : Env) := gate (v525 e) true
def v527 (e : Env) := gate (v526 e) (v147 e)
def v528 (e : Env) := gate (v527 e) true
def v529 (e : Env) := gate (v528 e) (v150 e)
def v530 (e : Env) := gate (v529 e) true
def v531 (e : Env) := gate (v530 e) true
def v532 (e : Env) := gate (v531 e) (v301 e)
def v533 (e : Env) := gate (v107 e) (e 18)
def v534 (e : Env) := gate (v532 e) true
def v535 (e : Env) := gate (v534 e) true
def v536 (e : Env) := gate (v533 e) true
def v537 (e : Env) := gate (v535 e) (v536 e)
def v538 (e : Env) := gate (v537 e) true
def v539 (e : Env) := gate (v498 e) true
def v540 (e : Env) := gate (v539 e) true
def v541 (e : Env) := gate (v538 e) true
def v542 (e : Env) := gate (v541 e) (v540 e)
def v543 (e : Env) := gate (v498 e) (e 19)
def v544 (e : Env) := gate (v542 e) true
def v545 (e : Env) := gate (v544 e) true
def v546 (e : Env) := gate (v543 e) true
def v547 (e : Env) := gate (v545 e) (v546 e)
def v548 (e : Env) := gate (v547 e) true
def v549 (e : Env) := gate (v402 e) (v491 e)
def v550 (e : Env) := gate (v549 e) true
def v551 (e : Env) := gate (v550 e) true
def v552 (e : Env) := gate (v551 e) (v459 e)
def v553 (e : Env) := gate (v552 e) true
def v554 (e : Env) := gate (v553 e) (v467 e)
def v555 (e : Env) := gate (v554 e) true
def v556 (e : Env) := gate (e 17) true
def v557 (e : Env) := gate (v555 e) (v556 e)
def v558 (e : Env) := gate (v557 e) true
def v559 (e : Env) := gate (v558 e) true
def v560 (e : Env) := gate (v559 e) (v401 e)
def v561 (e : Env) := gate (v556 e) true
def v562 (e : Env) := gate (v560 e) true
def v563 (e : Env) := gate (v562 e) (v561 e)
def v564 (e : Env) := gate (v475 e) (v491 e)
def v565 (e : Env) := gate (e 19) true
def v566 (e : Env) := gate (v565 e) (v412 e)
def v567 (e : Env) := gate (e 12) (v564 e)
def v568 (e : Env) := gate (v566 e) true
def v569 (e : Env) := gate (v568 e) true
def v570 (e : Env) := gate (v567 e) true
def v571 (e : Env) := gate (v569 e) (v570 e)
def v572 (e : Env) := gate (v571 e) true
def v573 (e : Env) := gate (v562 e) true
def v574 (e : Env) := gate (v561 e) (v573 e)
def v575 (e : Env) := gate (v572 e) true
def v576 (e : Env) := gate (v575 e) (v574 e)
def v577 (e : Env) := gate (v413 e) (v491 e)
def v578 (e : Env) := gate (v577 e) true
def v579 (e : Env) := gate (v578 e) (v412 e)
def v580 (e : Env) := gate (e 12) (e 19)
def v581 (e : Env) := gate (v579 e) true
def v582 (e : Env) := gate (v581 e) true
def v583 (e : Env) := gate (v580 e) true
def v584 (e : Env) := gate (v582 e) (v583 e)
def v585 (e : Env) := gate (v584 e) true
def v586 (e : Env) := gate (v585 e) true
def v587 (e : Env) := gate (v586 e) (v574 e)
def v588 (e : Env) := gate (e 11) (v560 e)
def v589 (e : Env) := gate (e 22) true
def v590 (e : Env) := gate (v589 e) true
def v591 (e : Env) := gate (v588 e) true
def v592 (e : Env) := gate (v590 e) (v591 e)
def v593 (e : Env) := gate (v592 e) true
def v594 (e : Env) := gate (v562 e) (v348 e)
def v595 (e : Env) := gate (e 11) (v563 e)
def v596 (e : Env) := gate (e 29) true
def v597 (e : Env) := gate (v596 e) true
def v598 (e : Env) := gate (v595 e) true
def v599 (e : Env) := gate (v597 e) (v598 e)
def v600 (e : Env) := gate (v599 e) true
def v601 (e : Env) := gate (v563 e) true
def v602 (e : Env) := gate (v601 e) (v348 e)
def v603 (e : Env) := gate (e 11) (v576 e)
def v604 (e : Env) := gate (e 36) true
def v605 (e : Env) := gate (v604 e) true
def v606 (e : Env) := gate (v603 e) true
def v607 (e : Env) := gate (v605 e) (v606 e)
def v608 (e : Env) := gate (v607 e) true
def v609 (e : Env) := gate (v576 e) true
def v610 (e : Env) := gate (v609 e) (v348 e)
def v611 (e : Env) := gate (e 11) (v587 e)
def v612 (e : Env) := gate (e 43) true
def v613 (e : Env) := gate (v612 e) true
def v614 (e : Env) := gate (v611 e) true
def v615 (e : Env) := gate (v613 e) (v614 e)
def v616 (e : Env) := gate (v615 e) true
def v617 (e : Env) := gate (v587 e) true
def v618 (e : Env) := gate (v617 e) (v348 e)
def signal (e : Env) (i : Nat) : Bool :=
  if i<67 then (if i<2 then decide (i=1) else e i) else
  (if i<376 then (if i<221 then (if i<144 then (if i<105 then (if i<86 then (if i<76 then (if i<71 then (if i<69 then (if i<68 then (if i=67 then (v0 e) else false) else (if i=68 then (v1 e) else false)) else (if i<70 then (if i=69 then (v2 e) else false) else (if i=70 then (v3 e) else false))) else (if i<73 then (if i<72 then (if i=71 then (v4 e) else false) else (if i=72 then (v5 e) else false)) else (if i<74 then (if i=73 then (v6 e) else false) else (if i<75 then (if i=74 then (v7 e) else false) else (if i=75 then (v8 e) else false))))) else (if i<81 then (if i<78 then (if i<77 then (if i=76 then (v9 e) else false) else (if i=77 then (v10 e) else false)) else (if i<79 then (if i=78 then (v11 e) else false) else (if i<80 then (if i=79 then (v12 e) else false) else (if i=80 then (v13 e) else false)))) else (if i<83 then (if i<82 then (if i=81 then (v14 e) else false) else (if i=82 then (v15 e) else false)) else (if i<84 then (if i=83 then (v16 e) else false) else (if i<85 then (if i=84 then (v17 e) else false) else (if i=85 then (v18 e) else false)))))) else (if i<95 then (if i<90 then (if i<88 then (if i<87 then (if i=86 then (v19 e) else false) else (if i=87 then (v20 e) else false)) else (if i<89 then (if i=88 then (v21 e) else false) else (if i=89 then (v22 e) else false))) else (if i<92 then (if i<91 then (if i=90 then (v23 e) else false) else (if i=91 then (v24 e) else false)) else (if i<93 then (if i=92 then (v25 e) else false) else (if i<94 then (if i=93 then (v26 e) else false) else (if i=94 then (v27 e) else false))))) else (if i<100 then (if i<97 then (if i<96 then (if i=95 then (v28 e) else false) else (if i=96 then (v29 e) else false)) else (if i<98 then (if i=97 then (v30 e) else false) else (if i<99 then (if i=98 then (v31 e) else false) else (if i=99 then (v32 e) else false)))) else (if i<102 then (if i<101 then (if i=100 then (v33 e) else false) else (if i=101 then (v34 e) else false)) else (if i<103 then (if i=102 then (v35 e) else false) else (if i<104 then (if i=103 then (v36 e) else false) else (if i=104 then (v37 e) else false))))))) else (if i<124 then (if i<114 then (if i<109 then (if i<107 then (if i<106 then (if i=105 then (v38 e) else false) else (if i=106 then (v39 e) else false)) else (if i<108 then (if i=107 then (v40 e) else false) else (if i=108 then (v41 e) else false))) else (if i<111 then (if i<110 then (if i=109 then (v42 e) else false) else (if i=110 then (v43 e) else false)) else (if i<112 then (if i=111 then (v44 e) else false) else (if i<113 then (if i=112 then (v45 e) else false) else (if i=113 then (v46 e) else false))))) else (if i<119 then (if i<116 then (if i<115 then (if i=114 then (v47 e) else false) else (if i=115 then (v48 e) else false)) else (if i<117 then (if i=116 then (v49 e) else false) else (if i<118 then (if i=117 then (v50 e) else false) else (if i=118 then (v51 e) else false)))) else (if i<121 then (if i<120 then (if i=119 then (v52 e) else false) else (if i=120 then (v53 e) else false)) else (if i<122 then (if i=121 then (v54 e) else false) else (if i<123 then (if i=122 then (v55 e) else false) else (if i=123 then (v56 e) else false)))))) else (if i<134 then (if i<129 then (if i<126 then (if i<125 then (if i=124 then (v57 e) else false) else (if i=125 then (v58 e) else false)) else (if i<127 then (if i=126 then (v59 e) else false) else (if i<128 then (if i=127 then (v60 e) else false) else (if i=128 then (v61 e) else false)))) else (if i<131 then (if i<130 then (if i=129 then (v62 e) else false) else (if i=130 then (v63 e) else false)) else (if i<132 then (if i=131 then (v64 e) else false) else (if i<133 then (if i=132 then (v65 e) else false) else (if i=133 then (v66 e) else false))))) else (if i<139 then (if i<136 then (if i<135 then (if i=134 then (v67 e) else false) else (if i=135 then (v68 e) else false)) else (if i<137 then (if i=136 then (v69 e) else false) else (if i<138 then (if i=137 then (v70 e) else false) else (if i=138 then (v71 e) else false)))) else (if i<141 then (if i<140 then (if i=139 then (v72 e) else false) else (if i=140 then (v73 e) else false)) else (if i<142 then (if i=141 then (v74 e) else false) else (if i<143 then (if i=142 then (v75 e) else false) else (if i=143 then (v76 e) else false)))))))) else (if i<182 then (if i<163 then (if i<153 then (if i<148 then (if i<146 then (if i<145 then (if i=144 then (v77 e) else false) else (if i=145 then (v78 e) else false)) else (if i<147 then (if i=146 then (v79 e) else false) else (if i=147 then (v80 e) else false))) else (if i<150 then (if i<149 then (if i=148 then (v81 e) else false) else (if i=149 then (v82 e) else false)) else (if i<151 then (if i=150 then (v83 e) else false) else (if i<152 then (if i=151 then (v84 e) else false) else (if i=152 then (v85 e) else false))))) else (if i<158 then (if i<155 then (if i<154 then (if i=153 then (v86 e) else false) else (if i=154 then (v87 e) else false)) else (if i<156 then (if i=155 then (v88 e) else false) else (if i<157 then (if i=156 then (v89 e) else false) else (if i=157 then (v90 e) else false)))) else (if i<160 then (if i<159 then (if i=158 then (v91 e) else false) else (if i=159 then (v92 e) else false)) else (if i<161 then (if i=160 then (v93 e) else false) else (if i<162 then (if i=161 then (v94 e) else false) else (if i=162 then (v95 e) else false)))))) else (if i<172 then (if i<167 then (if i<165 then (if i<164 then (if i=163 then (v96 e) else false) else (if i=164 then (v97 e) else false)) else (if i<166 then (if i=165 then (v98 e) else false) else (if i=166 then (v99 e) else false))) else (if i<169 then (if i<168 then (if i=167 then (v100 e) else false) else (if i=168 then (v101 e) else false)) else (if i<170 then (if i=169 then (v102 e) else false) else (if i<171 then (if i=170 then (v103 e) else false) else (if i=171 then (v104 e) else false))))) else (if i<177 then (if i<174 then (if i<173 then (if i=172 then (v105 e) else false) else (if i=173 then (v106 e) else false)) else (if i<175 then (if i=174 then (v107 e) else false) else (if i<176 then (if i=175 then (v108 e) else false) else (if i=176 then (v109 e) else false)))) else (if i<179 then (if i<178 then (if i=177 then (v110 e) else false) else (if i=178 then (v111 e) else false)) else (if i<180 then (if i=179 then (v112 e) else false) else (if i<181 then (if i=180 then (v113 e) else false) else (if i=181 then (v114 e) else false))))))) else (if i<201 then (if i<191 then (if i<186 then (if i<184 then (if i<183 then (if i=182 then (v115 e) else false) else (if i=183 then (v116 e) else false)) else (if i<185 then (if i=184 then (v117 e) else false) else (if i=185 then (v118 e) else false))) else (if i<188 then (if i<187 then (if i=186 then (v119 e) else false) else (if i=187 then (v120 e) else false)) else (if i<189 then (if i=188 then (v121 e) else false) else (if i<190 then (if i=189 then (v122 e) else false) else (if i=190 then (v123 e) else false))))) else (if i<196 then (if i<193 then (if i<192 then (if i=191 then (v124 e) else false) else (if i=192 then (v125 e) else false)) else (if i<194 then (if i=193 then (v126 e) else false) else (if i<195 then (if i=194 then (v127 e) else false) else (if i=195 then (v128 e) else false)))) else (if i<198 then (if i<197 then (if i=196 then (v129 e) else false) else (if i=197 then (v130 e) else false)) else (if i<199 then (if i=198 then (v131 e) else false) else (if i<200 then (if i=199 then (v132 e) else false) else (if i=200 then (v133 e) else false)))))) else (if i<211 then (if i<206 then (if i<203 then (if i<202 then (if i=201 then (v134 e) else false) else (if i=202 then (v135 e) else false)) else (if i<204 then (if i=203 then (v136 e) else false) else (if i<205 then (if i=204 then (v137 e) else false) else (if i=205 then (v138 e) else false)))) else (if i<208 then (if i<207 then (if i=206 then (v139 e) else false) else (if i=207 then (v140 e) else false)) else (if i<209 then (if i=208 then (v141 e) else false) else (if i<210 then (if i=209 then (v142 e) else false) else (if i=210 then (v143 e) else false))))) else (if i<216 then (if i<213 then (if i<212 then (if i=211 then (v144 e) else false) else (if i=212 then (v145 e) else false)) else (if i<214 then (if i=213 then (v146 e) else false) else (if i<215 then (if i=214 then (v147 e) else false) else (if i=215 then (v148 e) else false)))) else (if i<218 then (if i<217 then (if i=216 then (v149 e) else false) else (if i=217 then (v150 e) else false)) else (if i<219 then (if i=218 then (v151 e) else false) else (if i<220 then (if i=219 then (v152 e) else false) else (if i=220 then (v153 e) else false))))))))) else (if i<298 then (if i<259 then (if i<240 then (if i<230 then (if i<225 then (if i<223 then (if i<222 then (if i=221 then (v154 e) else false) else (if i=222 then (v155 e) else false)) else (if i<224 then (if i=223 then (v156 e) else false) else (if i=224 then (v157 e) else false))) else (if i<227 then (if i<226 then (if i=225 then (v158 e) else false) else (if i=226 then (v159 e) else false)) else (if i<228 then (if i=227 then (v160 e) else false) else (if i<229 then (if i=228 then (v161 e) else false) else (if i=229 then (v162 e) else false))))) else (if i<235 then (if i<232 then (if i<231 then (if i=230 then (v163 e) else false) else (if i=231 then (v164 e) else false)) else (if i<233 then (if i=232 then (v165 e) else false) else (if i<234 then (if i=233 then (v166 e) else false) else (if i=234 then (v167 e) else false)))) else (if i<237 then (if i<236 then (if i=235 then (v168 e) else false) else (if i=236 then (v169 e) else false)) else (if i<238 then (if i=237 then (v170 e) else false) else (if i<239 then (if i=238 then (v171 e) else false) else (if i=239 then (v172 e) else false)))))) else (if i<249 then (if i<244 then (if i<242 then (if i<241 then (if i=240 then (v173 e) else false) else (if i=241 then (v174 e) else false)) else (if i<243 then (if i=242 then (v175 e) else false) else (if i=243 then (v176 e) else false))) else (if i<246 then (if i<245 then (if i=244 then (v177 e) else false) else (if i=245 then (v178 e) else false)) else (if i<247 then (if i=246 then (v179 e) else false) else (if i<248 then (if i=247 then (v180 e) else false) else (if i=248 then (v181 e) else false))))) else (if i<254 then (if i<251 then (if i<250 then (if i=249 then (v182 e) else false) else (if i=250 then (v183 e) else false)) else (if i<252 then (if i=251 then (v184 e) else false) else (if i<253 then (if i=252 then (v185 e) else false) else (if i=253 then (v186 e) else false)))) else (if i<256 then (if i<255 then (if i=254 then (v187 e) else false) else (if i=255 then (v188 e) else false)) else (if i<257 then (if i=256 then (v189 e) else false) else (if i<258 then (if i=257 then (v190 e) else false) else (if i=258 then (v191 e) else false))))))) else (if i<278 then (if i<268 then (if i<263 then (if i<261 then (if i<260 then (if i=259 then (v192 e) else false) else (if i=260 then (v193 e) else false)) else (if i<262 then (if i=261 then (v194 e) else false) else (if i=262 then (v195 e) else false))) else (if i<265 then (if i<264 then (if i=263 then (v196 e) else false) else (if i=264 then (v197 e) else false)) else (if i<266 then (if i=265 then (v198 e) else false) else (if i<267 then (if i=266 then (v199 e) else false) else (if i=267 then (v200 e) else false))))) else (if i<273 then (if i<270 then (if i<269 then (if i=268 then (v201 e) else false) else (if i=269 then (v202 e) else false)) else (if i<271 then (if i=270 then (v203 e) else false) else (if i<272 then (if i=271 then (v204 e) else false) else (if i=272 then (v205 e) else false)))) else (if i<275 then (if i<274 then (if i=273 then (v206 e) else false) else (if i=274 then (v207 e) else false)) else (if i<276 then (if i=275 then (v208 e) else false) else (if i<277 then (if i=276 then (v209 e) else false) else (if i=277 then (v210 e) else false)))))) else (if i<288 then (if i<283 then (if i<280 then (if i<279 then (if i=278 then (v211 e) else false) else (if i=279 then (v212 e) else false)) else (if i<281 then (if i=280 then (v213 e) else false) else (if i<282 then (if i=281 then (v214 e) else false) else (if i=282 then (v215 e) else false)))) else (if i<285 then (if i<284 then (if i=283 then (v216 e) else false) else (if i=284 then (v217 e) else false)) else (if i<286 then (if i=285 then (v218 e) else false) else (if i<287 then (if i=286 then (v219 e) else false) else (if i=287 then (v220 e) else false))))) else (if i<293 then (if i<290 then (if i<289 then (if i=288 then (v221 e) else false) else (if i=289 then (v222 e) else false)) else (if i<291 then (if i=290 then (v223 e) else false) else (if i<292 then (if i=291 then (v224 e) else false) else (if i=292 then (v225 e) else false)))) else (if i<295 then (if i<294 then (if i=293 then (v226 e) else false) else (if i=294 then (v227 e) else false)) else (if i<296 then (if i=295 then (v228 e) else false) else (if i<297 then (if i=296 then (v229 e) else false) else (if i=297 then (v230 e) else false)))))))) else (if i<337 then (if i<317 then (if i<307 then (if i<302 then (if i<300 then (if i<299 then (if i=298 then (v231 e) else false) else (if i=299 then (v232 e) else false)) else (if i<301 then (if i=300 then (v233 e) else false) else (if i=301 then (v234 e) else false))) else (if i<304 then (if i<303 then (if i=302 then (v235 e) else false) else (if i=303 then (v236 e) else false)) else (if i<305 then (if i=304 then (v237 e) else false) else (if i<306 then (if i=305 then (v238 e) else false) else (if i=306 then (v239 e) else false))))) else (if i<312 then (if i<309 then (if i<308 then (if i=307 then (v240 e) else false) else (if i=308 then (v241 e) else false)) else (if i<310 then (if i=309 then (v242 e) else false) else (if i<311 then (if i=310 then (v243 e) else false) else (if i=311 then (v244 e) else false)))) else (if i<314 then (if i<313 then (if i=312 then (v245 e) else false) else (if i=313 then (v246 e) else false)) else (if i<315 then (if i=314 then (v247 e) else false) else (if i<316 then (if i=315 then (v248 e) else false) else (if i=316 then (v249 e) else false)))))) else (if i<327 then (if i<322 then (if i<319 then (if i<318 then (if i=317 then (v250 e) else false) else (if i=318 then (v251 e) else false)) else (if i<320 then (if i=319 then (v252 e) else false) else (if i<321 then (if i=320 then (v253 e) else false) else (if i=321 then (v254 e) else false)))) else (if i<324 then (if i<323 then (if i=322 then (v255 e) else false) else (if i=323 then (v256 e) else false)) else (if i<325 then (if i=324 then (v257 e) else false) else (if i<326 then (if i=325 then (v258 e) else false) else (if i=326 then (v259 e) else false))))) else (if i<332 then (if i<329 then (if i<328 then (if i=327 then (v260 e) else false) else (if i=328 then (v261 e) else false)) else (if i<330 then (if i=329 then (v262 e) else false) else (if i<331 then (if i=330 then (v263 e) else false) else (if i=331 then (v264 e) else false)))) else (if i<334 then (if i<333 then (if i=332 then (v265 e) else false) else (if i=333 then (v266 e) else false)) else (if i<335 then (if i=334 then (v267 e) else false) else (if i<336 then (if i=335 then (v268 e) else false) else (if i=336 then (v269 e) else false))))))) else (if i<356 then (if i<346 then (if i<341 then (if i<339 then (if i<338 then (if i=337 then (v270 e) else false) else (if i=338 then (v271 e) else false)) else (if i<340 then (if i=339 then (v272 e) else false) else (if i=340 then (v273 e) else false))) else (if i<343 then (if i<342 then (if i=341 then (v274 e) else false) else (if i=342 then (v275 e) else false)) else (if i<344 then (if i=343 then (v276 e) else false) else (if i<345 then (if i=344 then (v277 e) else false) else (if i=345 then (v278 e) else false))))) else (if i<351 then (if i<348 then (if i<347 then (if i=346 then (v279 e) else false) else (if i=347 then (v280 e) else false)) else (if i<349 then (if i=348 then (v281 e) else false) else (if i<350 then (if i=349 then (v282 e) else false) else (if i=350 then (v283 e) else false)))) else (if i<353 then (if i<352 then (if i=351 then (v284 e) else false) else (if i=352 then (v285 e) else false)) else (if i<354 then (if i=353 then (v286 e) else false) else (if i<355 then (if i=354 then (v287 e) else false) else (if i=355 then (v288 e) else false)))))) else (if i<366 then (if i<361 then (if i<358 then (if i<357 then (if i=356 then (v289 e) else false) else (if i=357 then (v290 e) else false)) else (if i<359 then (if i=358 then (v291 e) else false) else (if i<360 then (if i=359 then (v292 e) else false) else (if i=360 then (v293 e) else false)))) else (if i<363 then (if i<362 then (if i=361 then (v294 e) else false) else (if i=362 then (v295 e) else false)) else (if i<364 then (if i=363 then (v296 e) else false) else (if i<365 then (if i=364 then (v297 e) else false) else (if i=365 then (v298 e) else false))))) else (if i<371 then (if i<368 then (if i<367 then (if i=366 then (v299 e) else false) else (if i=367 then (v300 e) else false)) else (if i<369 then (if i=368 then (v301 e) else false) else (if i<370 then (if i=369 then (v302 e) else false) else (if i=370 then (v303 e) else false)))) else (if i<373 then (if i<372 then (if i=371 then (v304 e) else false) else (if i=372 then (v305 e) else false)) else (if i<374 then (if i=373 then (v306 e) else false) else (if i<375 then (if i=374 then (v307 e) else false) else (if i=375 then (v308 e) else false)))))))))) else (if i<531 then (if i<453 then (if i<414 then (if i<395 then (if i<385 then (if i<380 then (if i<378 then (if i<377 then (if i=376 then (v309 e) else false) else (if i=377 then (v310 e) else false)) else (if i<379 then (if i=378 then (v311 e) else false) else (if i=379 then (v312 e) else false))) else (if i<382 then (if i<381 then (if i=380 then (v313 e) else false) else (if i=381 then (v314 e) else false)) else (if i<383 then (if i=382 then (v315 e) else false) else (if i<384 then (if i=383 then (v316 e) else false) else (if i=384 then (v317 e) else false))))) else (if i<390 then (if i<387 then (if i<386 then (if i=385 then (v318 e) else false) else (if i=386 then (v319 e) else false)) else (if i<388 then (if i=387 then (v320 e) else false) else (if i<389 then (if i=388 then (v321 e) else false) else (if i=389 then (v322 e) else false)))) else (if i<392 then (if i<391 then (if i=390 then (v323 e) else false) else (if i=391 then (v324 e) else false)) else (if i<393 then (if i=392 then (v325 e) else false) else (if i<394 then (if i=393 then (v326 e) else false) else (if i=394 then (v327 e) else false)))))) else (if i<404 then (if i<399 then (if i<397 then (if i<396 then (if i=395 then (v328 e) else false) else (if i=396 then (v329 e) else false)) else (if i<398 then (if i=397 then (v330 e) else false) else (if i=398 then (v331 e) else false))) else (if i<401 then (if i<400 then (if i=399 then (v332 e) else false) else (if i=400 then (v333 e) else false)) else (if i<402 then (if i=401 then (v334 e) else false) else (if i<403 then (if i=402 then (v335 e) else false) else (if i=403 then (v336 e) else false))))) else (if i<409 then (if i<406 then (if i<405 then (if i=404 then (v337 e) else false) else (if i=405 then (v338 e) else false)) else (if i<407 then (if i=406 then (v339 e) else false) else (if i<408 then (if i=407 then (v340 e) else false) else (if i=408 then (v341 e) else false)))) else (if i<411 then (if i<410 then (if i=409 then (v342 e) else false) else (if i=410 then (v343 e) else false)) else (if i<412 then (if i=411 then (v344 e) else false) else (if i<413 then (if i=412 then (v345 e) else false) else (if i=413 then (v346 e) else false))))))) else (if i<433 then (if i<423 then (if i<418 then (if i<416 then (if i<415 then (if i=414 then (v347 e) else false) else (if i=415 then (v348 e) else false)) else (if i<417 then (if i=416 then (v349 e) else false) else (if i=417 then (v350 e) else false))) else (if i<420 then (if i<419 then (if i=418 then (v351 e) else false) else (if i=419 then (v352 e) else false)) else (if i<421 then (if i=420 then (v353 e) else false) else (if i<422 then (if i=421 then (v354 e) else false) else (if i=422 then (v355 e) else false))))) else (if i<428 then (if i<425 then (if i<424 then (if i=423 then (v356 e) else false) else (if i=424 then (v357 e) else false)) else (if i<426 then (if i=425 then (v358 e) else false) else (if i<427 then (if i=426 then (v359 e) else false) else (if i=427 then (v360 e) else false)))) else (if i<430 then (if i<429 then (if i=428 then (v361 e) else false) else (if i=429 then (v362 e) else false)) else (if i<431 then (if i=430 then (v363 e) else false) else (if i<432 then (if i=431 then (v364 e) else false) else (if i=432 then (v365 e) else false)))))) else (if i<443 then (if i<438 then (if i<435 then (if i<434 then (if i=433 then (v366 e) else false) else (if i=434 then (v367 e) else false)) else (if i<436 then (if i=435 then (v368 e) else false) else (if i<437 then (if i=436 then (v369 e) else false) else (if i=437 then (v370 e) else false)))) else (if i<440 then (if i<439 then (if i=438 then (v371 e) else false) else (if i=439 then (v372 e) else false)) else (if i<441 then (if i=440 then (v373 e) else false) else (if i<442 then (if i=441 then (v374 e) else false) else (if i=442 then (v375 e) else false))))) else (if i<448 then (if i<445 then (if i<444 then (if i=443 then (v376 e) else false) else (if i=444 then (v377 e) else false)) else (if i<446 then (if i=445 then (v378 e) else false) else (if i<447 then (if i=446 then (v379 e) else false) else (if i=447 then (v380 e) else false)))) else (if i<450 then (if i<449 then (if i=448 then (v381 e) else false) else (if i=449 then (v382 e) else false)) else (if i<451 then (if i=450 then (v383 e) else false) else (if i<452 then (if i=451 then (v384 e) else false) else (if i=452 then (v385 e) else false)))))))) else (if i<492 then (if i<472 then (if i<462 then (if i<457 then (if i<455 then (if i<454 then (if i=453 then (v386 e) else false) else (if i=454 then (v387 e) else false)) else (if i<456 then (if i=455 then (v388 e) else false) else (if i=456 then (v389 e) else false))) else (if i<459 then (if i<458 then (if i=457 then (v390 e) else false) else (if i=458 then (v391 e) else false)) else (if i<460 then (if i=459 then (v392 e) else false) else (if i<461 then (if i=460 then (v393 e) else false) else (if i=461 then (v394 e) else false))))) else (if i<467 then (if i<464 then (if i<463 then (if i=462 then (v395 e) else false) else (if i=463 then (v396 e) else false)) else (if i<465 then (if i=464 then (v397 e) else false) else (if i<466 then (if i=465 then (v398 e) else false) else (if i=466 then (v399 e) else false)))) else (if i<469 then (if i<468 then (if i=467 then (v400 e) else false) else (if i=468 then (v401 e) else false)) else (if i<470 then (if i=469 then (v402 e) else false) else (if i<471 then (if i=470 then (v403 e) else false) else (if i=471 then (v404 e) else false)))))) else (if i<482 then (if i<477 then (if i<474 then (if i<473 then (if i=472 then (v405 e) else false) else (if i=473 then (v406 e) else false)) else (if i<475 then (if i=474 then (v407 e) else false) else (if i<476 then (if i=475 then (v408 e) else false) else (if i=476 then (v409 e) else false)))) else (if i<479 then (if i<478 then (if i=477 then (v410 e) else false) else (if i=478 then (v411 e) else false)) else (if i<480 then (if i=479 then (v412 e) else false) else (if i<481 then (if i=480 then (v413 e) else false) else (if i=481 then (v414 e) else false))))) else (if i<487 then (if i<484 then (if i<483 then (if i=482 then (v415 e) else false) else (if i=483 then (v416 e) else false)) else (if i<485 then (if i=484 then (v417 e) else false) else (if i<486 then (if i=485 then (v418 e) else false) else (if i=486 then (v419 e) else false)))) else (if i<489 then (if i<488 then (if i=487 then (v420 e) else false) else (if i=488 then (v421 e) else false)) else (if i<490 then (if i=489 then (v422 e) else false) else (if i<491 then (if i=490 then (v423 e) else false) else (if i=491 then (v424 e) else false))))))) else (if i<511 then (if i<501 then (if i<496 then (if i<494 then (if i<493 then (if i=492 then (v425 e) else false) else (if i=493 then (v426 e) else false)) else (if i<495 then (if i=494 then (v427 e) else false) else (if i=495 then (v428 e) else false))) else (if i<498 then (if i<497 then (if i=496 then (v429 e) else false) else (if i=497 then (v430 e) else false)) else (if i<499 then (if i=498 then (v431 e) else false) else (if i<500 then (if i=499 then (v432 e) else false) else (if i=500 then (v433 e) else false))))) else (if i<506 then (if i<503 then (if i<502 then (if i=501 then (v434 e) else false) else (if i=502 then (v435 e) else false)) else (if i<504 then (if i=503 then (v436 e) else false) else (if i<505 then (if i=504 then (v437 e) else false) else (if i=505 then (v438 e) else false)))) else (if i<508 then (if i<507 then (if i=506 then (v439 e) else false) else (if i=507 then (v440 e) else false)) else (if i<509 then (if i=508 then (v441 e) else false) else (if i<510 then (if i=509 then (v442 e) else false) else (if i=510 then (v443 e) else false)))))) else (if i<521 then (if i<516 then (if i<513 then (if i<512 then (if i=511 then (v444 e) else false) else (if i=512 then (v445 e) else false)) else (if i<514 then (if i=513 then (v446 e) else false) else (if i<515 then (if i=514 then (v447 e) else false) else (if i=515 then (v448 e) else false)))) else (if i<518 then (if i<517 then (if i=516 then (v449 e) else false) else (if i=517 then (v450 e) else false)) else (if i<519 then (if i=518 then (v451 e) else false) else (if i<520 then (if i=519 then (v452 e) else false) else (if i=520 then (v453 e) else false))))) else (if i<526 then (if i<523 then (if i<522 then (if i=521 then (v454 e) else false) else (if i=522 then (v455 e) else false)) else (if i<524 then (if i=523 then (v456 e) else false) else (if i<525 then (if i=524 then (v457 e) else false) else (if i=525 then (v458 e) else false)))) else (if i<528 then (if i<527 then (if i=526 then (v459 e) else false) else (if i=527 then (v460 e) else false)) else (if i<529 then (if i=528 then (v461 e) else false) else (if i<530 then (if i=529 then (v462 e) else false) else (if i=530 then (v463 e) else false))))))))) else (if i<608 then (if i<569 then (if i<550 then (if i<540 then (if i<535 then (if i<533 then (if i<532 then (if i=531 then (v464 e) else false) else (if i=532 then (v465 e) else false)) else (if i<534 then (if i=533 then (v466 e) else false) else (if i=534 then (v467 e) else false))) else (if i<537 then (if i<536 then (if i=535 then (v468 e) else false) else (if i=536 then (v469 e) else false)) else (if i<538 then (if i=537 then (v470 e) else false) else (if i<539 then (if i=538 then (v471 e) else false) else (if i=539 then (v472 e) else false))))) else (if i<545 then (if i<542 then (if i<541 then (if i=540 then (v473 e) else false) else (if i=541 then (v474 e) else false)) else (if i<543 then (if i=542 then (v475 e) else false) else (if i<544 then (if i=543 then (v476 e) else false) else (if i=544 then (v477 e) else false)))) else (if i<547 then (if i<546 then (if i=545 then (v478 e) else false) else (if i=546 then (v479 e) else false)) else (if i<548 then (if i=547 then (v480 e) else false) else (if i<549 then (if i=548 then (v481 e) else false) else (if i=549 then (v482 e) else false)))))) else (if i<559 then (if i<554 then (if i<552 then (if i<551 then (if i=550 then (v483 e) else false) else (if i=551 then (v484 e) else false)) else (if i<553 then (if i=552 then (v485 e) else false) else (if i=553 then (v486 e) else false))) else (if i<556 then (if i<555 then (if i=554 then (v487 e) else false) else (if i=555 then (v488 e) else false)) else (if i<557 then (if i=556 then (v489 e) else false) else (if i<558 then (if i=557 then (v490 e) else false) else (if i=558 then (v491 e) else false))))) else (if i<564 then (if i<561 then (if i<560 then (if i=559 then (v492 e) else false) else (if i=560 then (v493 e) else false)) else (if i<562 then (if i=561 then (v494 e) else false) else (if i<563 then (if i=562 then (v495 e) else false) else (if i=563 then (v496 e) else false)))) else (if i<566 then (if i<565 then (if i=564 then (v497 e) else false) else (if i=565 then (v498 e) else false)) else (if i<567 then (if i=566 then (v499 e) else false) else (if i<568 then (if i=567 then (v500 e) else false) else (if i=568 then (v501 e) else false))))))) else (if i<588 then (if i<578 then (if i<573 then (if i<571 then (if i<570 then (if i=569 then (v502 e) else false) else (if i=570 then (v503 e) else false)) else (if i<572 then (if i=571 then (v504 e) else false) else (if i=572 then (v505 e) else false))) else (if i<575 then (if i<574 then (if i=573 then (v506 e) else false) else (if i=574 then (v507 e) else false)) else (if i<576 then (if i=575 then (v508 e) else false) else (if i<577 then (if i=576 then (v509 e) else false) else (if i=577 then (v510 e) else false))))) else (if i<583 then (if i<580 then (if i<579 then (if i=578 then (v511 e) else false) else (if i=579 then (v512 e) else false)) else (if i<581 then (if i=580 then (v513 e) else false) else (if i<582 then (if i=581 then (v514 e) else false) else (if i=582 then (v515 e) else false)))) else (if i<585 then (if i<584 then (if i=583 then (v516 e) else false) else (if i=584 then (v517 e) else false)) else (if i<586 then (if i=585 then (v518 e) else false) else (if i<587 then (if i=586 then (v519 e) else false) else (if i=587 then (v520 e) else false)))))) else (if i<598 then (if i<593 then (if i<590 then (if i<589 then (if i=588 then (v521 e) else false) else (if i=589 then (v522 e) else false)) else (if i<591 then (if i=590 then (v523 e) else false) else (if i<592 then (if i=591 then (v524 e) else false) else (if i=592 then (v525 e) else false)))) else (if i<595 then (if i<594 then (if i=593 then (v526 e) else false) else (if i=594 then (v527 e) else false)) else (if i<596 then (if i=595 then (v528 e) else false) else (if i<597 then (if i=596 then (v529 e) else false) else (if i=597 then (v530 e) else false))))) else (if i<603 then (if i<600 then (if i<599 then (if i=598 then (v531 e) else false) else (if i=599 then (v532 e) else false)) else (if i<601 then (if i=600 then (v533 e) else false) else (if i<602 then (if i=601 then (v534 e) else false) else (if i=602 then (v535 e) else false)))) else (if i<605 then (if i<604 then (if i=603 then (v536 e) else false) else (if i=604 then (v537 e) else false)) else (if i<606 then (if i=605 then (v538 e) else false) else (if i<607 then (if i=606 then (v539 e) else false) else (if i=607 then (v540 e) else false)))))))) else (if i<647 then (if i<627 then (if i<617 then (if i<612 then (if i<610 then (if i<609 then (if i=608 then (v541 e) else false) else (if i=609 then (v542 e) else false)) else (if i<611 then (if i=610 then (v543 e) else false) else (if i=611 then (v544 e) else false))) else (if i<614 then (if i<613 then (if i=612 then (v545 e) else false) else (if i=613 then (v546 e) else false)) else (if i<615 then (if i=614 then (v547 e) else false) else (if i<616 then (if i=615 then (v548 e) else false) else (if i=616 then (v549 e) else false))))) else (if i<622 then (if i<619 then (if i<618 then (if i=617 then (v550 e) else false) else (if i=618 then (v551 e) else false)) else (if i<620 then (if i=619 then (v552 e) else false) else (if i<621 then (if i=620 then (v553 e) else false) else (if i=621 then (v554 e) else false)))) else (if i<624 then (if i<623 then (if i=622 then (v555 e) else false) else (if i=623 then (v556 e) else false)) else (if i<625 then (if i=624 then (v557 e) else false) else (if i<626 then (if i=625 then (v558 e) else false) else (if i=626 then (v559 e) else false)))))) else (if i<637 then (if i<632 then (if i<629 then (if i<628 then (if i=627 then (v560 e) else false) else (if i=628 then (v561 e) else false)) else (if i<630 then (if i=629 then (v562 e) else false) else (if i<631 then (if i=630 then (v563 e) else false) else (if i=631 then (v564 e) else false)))) else (if i<634 then (if i<633 then (if i=632 then (v565 e) else false) else (if i=633 then (v566 e) else false)) else (if i<635 then (if i=634 then (v567 e) else false) else (if i<636 then (if i=635 then (v568 e) else false) else (if i=636 then (v569 e) else false))))) else (if i<642 then (if i<639 then (if i<638 then (if i=637 then (v570 e) else false) else (if i=638 then (v571 e) else false)) else (if i<640 then (if i=639 then (v572 e) else false) else (if i<641 then (if i=640 then (v573 e) else false) else (if i=641 then (v574 e) else false)))) else (if i<644 then (if i<643 then (if i=642 then (v575 e) else false) else (if i=643 then (v576 e) else false)) else (if i<645 then (if i=644 then (v577 e) else false) else (if i<646 then (if i=645 then (v578 e) else false) else (if i=646 then (v579 e) else false))))))) else (if i<666 then (if i<656 then (if i<651 then (if i<649 then (if i<648 then (if i=647 then (v580 e) else false) else (if i=648 then (v581 e) else false)) else (if i<650 then (if i=649 then (v582 e) else false) else (if i=650 then (v583 e) else false))) else (if i<653 then (if i<652 then (if i=651 then (v584 e) else false) else (if i=652 then (v585 e) else false)) else (if i<654 then (if i=653 then (v586 e) else false) else (if i<655 then (if i=654 then (v587 e) else false) else (if i=655 then (v588 e) else false))))) else (if i<661 then (if i<658 then (if i<657 then (if i=656 then (v589 e) else false) else (if i=657 then (v590 e) else false)) else (if i<659 then (if i=658 then (v591 e) else false) else (if i<660 then (if i=659 then (v592 e) else false) else (if i=660 then (v593 e) else false)))) else (if i<663 then (if i<662 then (if i=661 then (v594 e) else false) else (if i=662 then (v595 e) else false)) else (if i<664 then (if i=663 then (v596 e) else false) else (if i<665 then (if i=664 then (v597 e) else false) else (if i=665 then (v598 e) else false)))))) else (if i<676 then (if i<671 then (if i<668 then (if i<667 then (if i=666 then (v599 e) else false) else (if i=667 then (v600 e) else false)) else (if i<669 then (if i=668 then (v601 e) else false) else (if i<670 then (if i=669 then (v602 e) else false) else (if i=670 then (v603 e) else false)))) else (if i<673 then (if i<672 then (if i=671 then (v604 e) else false) else (if i=672 then (v605 e) else false)) else (if i<674 then (if i=673 then (v606 e) else false) else (if i<675 then (if i=674 then (v607 e) else false) else (if i=675 then (v608 e) else false))))) else (if i<681 then (if i<678 then (if i<677 then (if i=676 then (v609 e) else false) else (if i=677 then (v610 e) else false)) else (if i<679 then (if i=678 then (v611 e) else false) else (if i<680 then (if i=679 then (v612 e) else false) else (if i=680 then (v613 e) else false)))) else (if i<683 then (if i<682 then (if i=681 then (v614 e) else false) else (if i=682 then (v615 e) else false)) else (if i<684 then (if i=683 then (v616 e) else false) else (if i<685 then (if i=684 then (v617 e) else false) else (if i=685 then (v618 e) else false)))))))))))
def feedback (e : Env) (i : Nat) : Bool :=
  (if i<25 then (if i<13 then (if i<7 then (if i<4 then (if i<3 then (if i=2 then (v5 e) else false) else (if i=3 then (e 2) else false)) else (if i<5 then (if i=4 then (v10 e) else false) else (if i<6 then (if i=5 then (v106 e) else false) else (if i=6 then (v170 e) else false)))) else (if i<10 then (if i<8 then (if i=7 then (v220 e) else false) else (if i<9 then (if i=8 then (v262 e) else false) else (if i=9 then (v300 e) else false))) else (if i<11 then (if i=10 then (v438 e) else false) else (if i<12 then (if i=11 then (v308 e) else false) else (if i=12 then (v346 e) else false))))) else (if i<19 then (if i<16 then (if i<14 then (if i=13 then (v442 e) else false) else (if i<15 then (if i=14 then (v449 e) else false) else (if i=15 then (v458 e) else false))) else (if i<17 then (if i=16 then (v466 e) else false) else (if i<18 then (if i=17 then (v474 e) else false) else (if i=18 then (v490 e) else false)))) else (if i<22 then (if i<20 then (if i=19 then (v548 e) else false) else (if i<21 then (if i=20 then (e 63) else false) else (if i=21 then (e 20) else false))) else (if i<23 then (if i=22 then (e 21) else false) else (if i<24 then (if i=23 then (v593 e) else false) else (if i=24 then (e 23) else false)))))) else (if i<36 then (if i<30 then (if i<27 then (if i<26 then (if i=25 then (v594 e) else false) else (if i=26 then (e 25) else false)) else (if i<28 then (if i=27 then (e 64) else false) else (if i<29 then (if i=28 then (e 27) else false) else (if i=29 then (e 28) else false)))) else (if i<33 then (if i<31 then (if i=30 then (v600 e) else false) else (if i<32 then (if i=31 then (e 30) else false) else (if i=32 then (v602 e) else false))) else (if i<34 then (if i=33 then (e 32) else false) else (if i<35 then (if i=34 then (e 65) else false) else (if i=35 then (e 34) else false))))) else (if i<42 then (if i<39 then (if i<37 then (if i=36 then (e 35) else false) else (if i<38 then (if i=37 then (v608 e) else false) else (if i=38 then (e 37) else false))) else (if i<40 then (if i=39 then (v610 e) else false) else (if i<41 then (if i=40 then (e 39) else false) else (if i=41 then (e 66) else false)))) else (if i<45 then (if i<43 then (if i=42 then (e 41) else false) else (if i<44 then (if i=43 then (e 42) else false) else (if i=44 then (v616 e) else false))) else (if i<46 then (if i=45 then (e 44) else false) else (if i<47 then (if i=46 then (v618 e) else false) else (if i=47 then (e 46) else false)))))))
def out_halt (e : Env) : Bool := (v98 e)
def out_aV (e : Env) : Bool := (e 24)
def out_bV (e : Env) : Bool := (e 26)
def out_aE (e : Env) : Bool := (e 31)
def out_bE (e : Env) : Bool := (e 33)
def out_aL (e : Env) : Bool := (e 38)
def out_bL (e : Env) : Bool := (e 40)
def out_aR (e : Env) : Bool := (e 45)
def out_bR (e : Env) : Bool := (e 47)
def out_probeA (e : Env) : Bool := (e 2)
def out_probeB (e : Env) : Bool := (v5 e)
def out_probeClock (e : Env) : Bool := true
def legs (i : Nat) : Nat × Nat :=
  (if i<376 then (if i<221 then (if i<144 then (if i<105 then (if i<86 then (if i<76 then (if i<71 then (if i<69 then (if i<68 then (if i=67 then (2,1) else (0,0)) else (if i=68 then (67,1) else (0,0))) else (if i<70 then (if i=69 then (3,1) else (0,0)) else (if i=70 then (68,69) else (0,0)))) else (if i<73 then (if i<72 then (if i=71 then (70,1) else (0,0)) else (if i=72 then (71,1) else (0,0))) else (if i<74 then (if i=73 then (4,1) else (0,0)) else (if i<75 then (if i=74 then (73,1) else (0,0)) else (if i=75 then (48,1) else (0,0)))))) else (if i<81 then (if i<78 then (if i<77 then (if i=76 then (74,75) else (0,0)) else (if i=77 then (76,1) else (0,0))) else (if i<79 then (if i=78 then (5,1) else (0,0)) else (if i<80 then (if i=79 then (49,1) else (0,0)) else (if i=80 then (78,1) else (0,0))))) else (if i<83 then (if i<82 then (if i=81 then (80,74) else (0,0)) else (if i=82 then (79,1) else (0,0))) else (if i<84 then (if i=83 then (82,81) else (0,0)) else (if i<85 then (if i=84 then (10,1) else (0,0)) else (if i=85 then (6,1) else (0,0))))))) else (if i<95 then (if i<90 then (if i<88 then (if i<87 then (if i=86 then (7,1) else (0,0)) else (if i=87 then (8,1) else (0,0))) else (if i<89 then (if i=88 then (9,1) else (0,0)) else (if i=89 then (85,1) else (0,0)))) else (if i<92 then (if i<91 then (if i=90 then (89,1) else (0,0)) else (if i=91 then (86,1) else (0,0))) else (if i<93 then (if i=92 then (91,90) else (0,0)) else (if i<94 then (if i=93 then (87,1) else (0,0)) else (if i=94 then (93,92) else (0,0)))))) else (if i<100 then (if i<97 then (if i<96 then (if i=95 then (88,1) else (0,0)) else (if i=96 then (95,94) else (0,0))) else (if i<98 then (if i=97 then (83,1) else (0,0)) else (if i<99 then (if i=98 then (97,1) else (0,0)) else (if i=99 then (84,1) else (0,0))))) else (if i<102 then (if i<101 then (if i=100 then (99,98) else (0,0)) else (if i=101 then (96,1) else (0,0))) else (if i<103 then (if i=102 then (101,100) else (0,0)) else (if i<104 then (if i=103 then (91,89) else (0,0)) else (if i=104 then (93,103) else (0,0)))))))) else (if i<124 then (if i<114 then (if i<109 then (if i<107 then (if i<106 then (if i=105 then (95,104) else (0,0)) else (if i=106 then (105,1) else (0,0))) else (if i<108 then (if i=107 then (106,100) else (0,0)) else (if i=108 then (86,90) else (0,0)))) else (if i<111 then (if i<110 then (if i=109 then (93,108) else (0,0)) else (if i=110 then (95,109) else (0,0))) else (if i<112 then (if i=111 then (110,1) else (0,0)) else (if i<113 then (if i=112 then (111,100) else (0,0)) else (if i=113 then (86,89) else (0,0)))))) else (if i<119 then (if i<116 then (if i<115 then (if i=114 then (93,113) else (0,0)) else (if i=115 then (95,114) else (0,0))) else (if i<117 then (if i=116 then (115,1) else (0,0)) else (if i<118 then (if i=117 then (116,100) else (0,0)) else (if i=118 then (87,92) else (0,0))))) else (if i<121 then (if i<120 then (if i=119 then (95,118) else (0,0)) else (if i=120 then (119,1) else (0,0))) else (if i<122 then (if i=121 then (120,100) else (0,0)) else (if i<123 then (if i=122 then (87,103) else (0,0)) else (if i=123 then (95,122) else (0,0))))))) else (if i<134 then (if i<129 then (if i<126 then (if i<125 then (if i=124 then (123,1) else (0,0)) else (if i=125 then (124,100) else (0,0))) else (if i<127 then (if i=126 then (87,108) else (0,0)) else (if i<128 then (if i=127 then (95,126) else (0,0)) else (if i=128 then (127,1) else (0,0))))) else (if i<131 then (if i<130 then (if i=129 then (128,100) else (0,0)) else (if i=130 then (87,113) else (0,0))) else (if i<132 then (if i=131 then (95,130) else (0,0)) else (if i<133 then (if i=132 then (131,1) else (0,0)) else (if i=133 then (132,100) else (0,0)))))) else (if i<139 then (if i<136 then (if i<135 then (if i=134 then (88,94) else (0,0)) else (if i=135 then (134,1) else (0,0))) else (if i<137 then (if i=136 then (135,100) else (0,0)) else (if i<138 then (if i=137 then (88,104) else (0,0)) else (if i=138 then (137,1) else (0,0))))) else (if i<141 then (if i<140 then (if i=139 then (138,100) else (0,0)) else (if i=140 then (88,109) else (0,0))) else (if i<142 then (if i=141 then (140,1) else (0,0)) else (if i<143 then (if i=142 then (141,100) else (0,0)) else (if i=143 then (88,114) else (0,0))))))))) else (if i<182 then (if i<163 then (if i<153 then (if i<148 then (if i<146 then (if i<145 then (if i=144 then (143,1) else (0,0)) else (if i=145 then (144,100) else (0,0))) else (if i<147 then (if i=146 then (88,118) else (0,0)) else (if i=147 then (146,1) else (0,0)))) else (if i<150 then (if i<149 then (if i=148 then (147,100) else (0,0)) else (if i=149 then (88,122) else (0,0))) else (if i<151 then (if i=150 then (149,1) else (0,0)) else (if i<152 then (if i=151 then (150,100) else (0,0)) else (if i=152 then (88,126) else (0,0)))))) else (if i<158 then (if i<155 then (if i<154 then (if i=153 then (152,1) else (0,0)) else (if i=154 then (153,100) else (0,0))) else (if i<156 then (if i=155 then (84,98) else (0,0)) else (if i<157 then (if i=156 then (101,155) else (0,0)) else (if i=157 then (106,155) else (0,0))))) else (if i<160 then (if i<159 then (if i=158 then (111,155) else (0,0)) else (if i=159 then (116,155) else (0,0))) else (if i<161 then (if i=160 then (120,155) else (0,0)) else (if i<162 then (if i=161 then (124,155) else (0,0)) else (if i=162 then (128,155) else (0,0))))))) else (if i<172 then (if i<167 then (if i<165 then (if i<164 then (if i=163 then (132,155) else (0,0)) else (if i=164 then (135,155) else (0,0))) else (if i<166 then (if i=165 then (138,155) else (0,0)) else (if i=166 then (141,155) else (0,0)))) else (if i<169 then (if i<168 then (if i=167 then (144,155) else (0,0)) else (if i=168 then (147,155) else (0,0))) else (if i<170 then (if i=169 then (150,155) else (0,0)) else (if i<171 then (if i=170 then (153,155) else (0,0)) else (if i=171 then (165,1) else (0,0)))))) else (if i<177 then (if i<174 then (if i<173 then (if i=172 then (80,171) else (0,0)) else (if i=173 then (172,1) else (0,0))) else (if i<175 then (if i=174 then (165,83) else (0,0)) else (if i<176 then (if i=175 then (75,1) else (0,0)) else (if i=176 then (174,1) else (0,0))))) else (if i<179 then (if i<178 then (if i=177 then (175,176) else (0,0)) else (if i=178 then (177,1) else (0,0))) else (if i<180 then (if i=179 then (102,1) else (0,0)) else (if i<181 then (if i=180 then (179,1) else (0,0)) else (if i=181 then (117,1) else (0,0)))))))) else (if i<201 then (if i<191 then (if i<186 then (if i<184 then (if i<183 then (if i=182 then (180,181) else (0,0)) else (if i=183 then (182,1) else (0,0))) else (if i<185 then (if i=184 then (125,1) else (0,0)) else (if i=185 then (183,184) else (0,0)))) else (if i<188 then (if i<187 then (if i=186 then (185,1) else (0,0)) else (if i=187 then (129,1) else (0,0))) else (if i<189 then (if i=188 then (186,187) else (0,0)) else (if i<190 then (if i=189 then (188,1) else (0,0)) else (if i=190 then (142,1) else (0,0)))))) else (if i<196 then (if i<193 then (if i<192 then (if i=191 then (189,190) else (0,0)) else (if i=192 then (191,1) else (0,0))) else (if i<194 then (if i=193 then (148,1) else (0,0)) else (if i<195 then (if i=194 then (192,193) else (0,0)) else (if i=195 then (194,1) else (0,0))))) else (if i<198 then (if i<197 then (if i=196 then (154,1) else (0,0)) else (if i=197 then (195,196) else (0,0))) else (if i<199 then (if i=198 then (197,1) else (0,0)) else (if i<200 then (if i=199 then (160,1) else (0,0)) else (if i=200 then (198,199) else (0,0))))))) else (if i<211 then (if i<206 then (if i<203 then (if i<202 then (if i=201 then (200,1) else (0,0)) else (if i=202 then (161,1) else (0,0))) else (if i<204 then (if i=203 then (201,202) else (0,0)) else (if i<205 then (if i=204 then (203,1) else (0,0)) else (if i=205 then (164,1) else (0,0))))) else (if i<208 then (if i<207 then (if i=206 then (204,205) else (0,0)) else (if i=207 then (206,1) else (0,0))) else (if i<209 then (if i=208 then (166,1) else (0,0)) else (if i<210 then (if i=209 then (207,208) else (0,0)) else (if i=210 then (209,1) else (0,0)))))) else (if i<216 then (if i<213 then (if i<212 then (if i=211 then (167,1) else (0,0)) else (if i=212 then (210,211) else (0,0))) else (if i<214 then (if i=213 then (212,1) else (0,0)) else (if i<215 then (if i=214 then (168,1) else (0,0)) else (if i=215 then (213,214) else (0,0))))) else (if i<218 then (if i<217 then (if i=216 then (215,1) else (0,0)) else (if i=217 then (170,1) else (0,0))) else (if i<219 then (if i=218 then (216,217) else (0,0)) else (if i<220 then (if i=219 then (218,1) else (0,0)) else (if i=220 then (50,1) else (0,0)))))))))) else (if i<298 then (if i<259 then (if i<240 then (if i<230 then (if i<225 then (if i<223 then (if i<222 then (if i=221 then (220,175) else (0,0)) else (if i=222 then (48,219) else (0,0))) else (if i<224 then (if i=223 then (221,1) else (0,0)) else (if i=224 then (223,1) else (0,0)))) else (if i<227 then (if i<226 then (if i=225 then (222,1) else (0,0)) else (if i=226 then (224,225) else (0,0))) else (if i<228 then (if i=227 then (226,1) else (0,0)) else (if i<229 then (if i=228 then (178,1) else (0,0)) else (if i=229 then (228,1) else (0,0)))))) else (if i<235 then (if i<232 then (if i<231 then (if i=230 then (227,1) else (0,0)) else (if i=231 then (230,229) else (0,0))) else (if i<233 then (if i=232 then (178,6) else (0,0)) else (if i<234 then (if i=233 then (231,1) else (0,0)) else (if i=234 then (233,1) else (0,0))))) else (if i<237 then (if i<236 then (if i=235 then (232,1) else (0,0)) else (if i=236 then (234,235) else (0,0))) else (if i<238 then (if i=237 then (236,1) else (0,0)) else (if i<239 then (if i=238 then (107,1) else (0,0)) else (if i=239 then (238,1) else (0,0))))))) else (if i<249 then (if i<244 then (if i<242 then (if i<241 then (if i=240 then (112,1) else (0,0)) else (if i=241 then (239,240) else (0,0))) else (if i<243 then (if i=242 then (241,1) else (0,0)) else (if i=243 then (242,184) else (0,0)))) else (if i<246 then (if i<245 then (if i=244 then (243,1) else (0,0)) else (if i=245 then (244,187) else (0,0))) else (if i<247 then (if i=246 then (245,1) else (0,0)) else (if i<248 then (if i=247 then (139,1) else (0,0)) else (if i=248 then (246,247) else (0,0)))))) else (if i<254 then (if i<251 then (if i<250 then (if i=249 then (248,1) else (0,0)) else (if i=250 then (249,190) else (0,0))) else (if i<252 then (if i=251 then (250,1) else (0,0)) else (if i<253 then (if i=252 then (151,1) else (0,0)) else (if i=253 then (251,252) else (0,0))))) else (if i<256 then (if i<255 then (if i=254 then (253,1) else (0,0)) else (if i=255 then (254,199) else (0,0))) else (if i<257 then (if i=256 then (255,1) else (0,0)) else (if i<258 then (if i=257 then (256,202) else (0,0)) else (if i=258 then (257,1) else (0,0)))))))) else (if i<278 then (if i<268 then (if i<263 then (if i<261 then (if i<260 then (if i=259 then (162,1) else (0,0)) else (if i=260 then (258,259) else (0,0))) else (if i<262 then (if i=261 then (260,1) else (0,0)) else (if i=262 then (163,1) else (0,0)))) else (if i<265 then (if i<264 then (if i=263 then (261,262) else (0,0)) else (if i=264 then (263,1) else (0,0))) else (if i<266 then (if i=265 then (264,211) else (0,0)) else (if i<267 then (if i=266 then (265,1) else (0,0)) else (if i=267 then (266,214) else (0,0)))))) else (if i<273 then (if i<270 then (if i<269 then (if i=268 then (267,1) else (0,0)) else (if i=269 then (169,1) else (0,0))) else (if i<271 then (if i=270 then (268,269) else (0,0)) else (if i<272 then (if i=271 then (270,1) else (0,0)) else (if i=272 then (51,1) else (0,0))))) else (if i<275 then (if i<274 then (if i=273 then (272,175) else (0,0)) else (if i=274 then (48,271) else (0,0))) else (if i<276 then (if i=275 then (273,1) else (0,0)) else (if i<277 then (if i=276 then (275,1) else (0,0)) else (if i=277 then (274,1) else (0,0))))))) else (if i<288 then (if i<283 then (if i<280 then (if i<279 then (if i=278 then (276,277) else (0,0)) else (if i=279 then (278,1) else (0,0))) else (if i<281 then (if i=280 then (279,1) else (0,0)) else (if i<282 then (if i=281 then (280,229) else (0,0)) else (if i=282 then (178,7) else (0,0))))) else (if i<285 then (if i<284 then (if i=283 then (281,1) else (0,0)) else (if i=284 then (283,1) else (0,0))) else (if i<286 then (if i=285 then (282,1) else (0,0)) else (if i<287 then (if i=286 then (284,285) else (0,0)) else (if i=287 then (286,1) else (0,0)))))) else (if i<293 then (if i<290 then (if i<289 then (if i=288 then (240,1) else (0,0)) else (if i=289 then (288,181) else (0,0))) else (if i<291 then (if i=290 then (289,1) else (0,0)) else (if i<292 then (if i=291 then (290,187) else (0,0)) else (if i=292 then (291,1) else (0,0))))) else (if i<295 then (if i<294 then (if i=293 then (145,1) else (0,0)) else (if i=294 then (292,293) else (0,0))) else (if i<296 then (if i=295 then (294,1) else (0,0)) else (if i<297 then (if i=296 then (295,196) else (0,0)) else (if i=297 then (296,1) else (0,0))))))))) else (if i<337 then (if i<317 then (if i<307 then (if i<302 then (if i<300 then (if i<299 then (if i=298 then (158,1) else (0,0)) else (if i=299 then (297,298) else (0,0))) else (if i<301 then (if i=300 then (299,1) else (0,0)) else (if i=301 then (159,1) else (0,0)))) else (if i<304 then (if i<303 then (if i=302 then (300,301) else (0,0)) else (if i=303 then (302,1) else (0,0))) else (if i<305 then (if i=304 then (303,259) else (0,0)) else (if i<306 then (if i=305 then (304,1) else (0,0)) else (if i=306 then (305,262) else (0,0)))))) else (if i<312 then (if i<309 then (if i<308 then (if i=307 then (306,1) else (0,0)) else (if i=308 then (307,208) else (0,0))) else (if i<310 then (if i=309 then (308,1) else (0,0)) else (if i<311 then (if i=310 then (309,269) else (0,0)) else (if i=311 then (310,1) else (0,0))))) else (if i<314 then (if i<313 then (if i=312 then (311,217) else (0,0)) else (if i=313 then (312,1) else (0,0))) else (if i<315 then (if i=314 then (52,1) else (0,0)) else (if i<316 then (if i=315 then (314,175) else (0,0)) else (if i=316 then (48,313) else (0,0))))))) else (if i<327 then (if i<322 then (if i<319 then (if i<318 then (if i=317 then (315,1) else (0,0)) else (if i=318 then (317,1) else (0,0))) else (if i<320 then (if i=319 then (316,1) else (0,0)) else (if i<321 then (if i=320 then (318,319) else (0,0)) else (if i=321 then (320,1) else (0,0))))) else (if i<324 then (if i<323 then (if i=322 then (321,1) else (0,0)) else (if i=323 then (322,229) else (0,0))) else (if i<325 then (if i=324 then (178,8) else (0,0)) else (if i<326 then (if i=325 then (323,1) else (0,0)) else (if i=326 then (325,1) else (0,0)))))) else (if i<332 then (if i<329 then (if i<328 then (if i=327 then (324,1) else (0,0)) else (if i=328 then (326,327) else (0,0))) else (if i<330 then (if i=329 then (328,1) else (0,0)) else (if i<331 then (if i=330 then (133,1) else (0,0)) else (if i=331 then (330,1) else (0,0))))) else (if i<334 then (if i<333 then (if i=332 then (331,247) else (0,0)) else (if i=333 then (332,1) else (0,0))) else (if i<335 then (if i=334 then (333,190) else (0,0)) else (if i<336 then (if i=335 then (334,1) else (0,0)) else (if i=336 then (335,293) else (0,0)))))))) else (if i<356 then (if i<346 then (if i<341 then (if i<339 then (if i<338 then (if i=337 then (336,1) else (0,0)) else (if i=338 then (337,196) else (0,0))) else (if i<340 then (if i=339 then (338,1) else (0,0)) else (if i=340 then (339,205) else (0,0)))) else (if i<343 then (if i<342 then (if i=341 then (340,1) else (0,0)) else (if i=342 then (341,208) else (0,0))) else (if i<344 then (if i=343 then (342,1) else (0,0)) else (if i<345 then (if i=344 then (343,211) else (0,0)) else (if i=345 then (344,1) else (0,0)))))) else (if i<351 then (if i<348 then (if i<347 then (if i=346 then (345,214) else (0,0)) else (if i=347 then (346,1) else (0,0))) else (if i<349 then (if i=348 then (347,269) else (0,0)) else (if i<350 then (if i=349 then (348,1) else (0,0)) else (if i=350 then (349,217) else (0,0))))) else (if i<353 then (if i<352 then (if i=351 then (350,1) else (0,0)) else (if i=352 then (53,1) else (0,0))) else (if i<354 then (if i=353 then (352,175) else (0,0)) else (if i<355 then (if i=354 then (48,351) else (0,0)) else (if i=355 then (353,1) else (0,0))))))) else (if i<366 then (if i<361 then (if i<358 then (if i<357 then (if i=356 then (355,1) else (0,0)) else (if i=357 then (354,1) else (0,0))) else (if i<359 then (if i=358 then (356,357) else (0,0)) else (if i<360 then (if i=359 then (358,1) else (0,0)) else (if i=360 then (359,1) else (0,0))))) else (if i<363 then (if i<362 then (if i=361 then (360,229) else (0,0)) else (if i=362 then (178,9) else (0,0))) else (if i<364 then (if i=363 then (361,1) else (0,0)) else (if i<365 then (if i=364 then (363,1) else (0,0)) else (if i=365 then (362,1) else (0,0)))))) else (if i<371 then (if i<368 then (if i<367 then (if i=366 then (364,365) else (0,0)) else (if i=367 then (366,1) else (0,0))) else (if i<369 then (if i=368 then (176,1) else (0,0)) else (if i<370 then (if i=369 then (69,368) else (0,0)) else (if i=370 then (174,11) else (0,0))))) else (if i<373 then (if i<372 then (if i=371 then (369,1) else (0,0)) else (if i=372 then (371,1) else (0,0))) else (if i<374 then (if i=373 then (370,1) else (0,0)) else (if i<375 then (if i=374 then (372,373) else (0,0)) else (if i=375 then (374,1) else (0,0))))))))))) else (if i<531 then (if i<453 then (if i<414 then (if i<395 then (if i<385 then (if i<380 then (if i<378 then (if i<377 then (if i=376 then (180,238) else (0,0)) else (if i=377 then (376,1) else (0,0))) else (if i<379 then (if i=378 then (121,1) else (0,0)) else (if i=379 then (377,378) else (0,0)))) else (if i<382 then (if i<381 then (if i=380 then (379,1) else (0,0)) else (if i=381 then (136,1) else (0,0))) else (if i<383 then (if i=382 then (380,381) else (0,0)) else (if i<384 then (if i=383 then (382,1) else (0,0)) else (if i=384 then (383,190) else (0,0)))))) else (if i<390 then (if i<387 then (if i<386 then (if i=385 then (384,1) else (0,0)) else (if i=386 then (385,293) else (0,0))) else (if i<388 then (if i=387 then (386,1) else (0,0)) else (if i<389 then (if i=388 then (387,196) else (0,0)) else (if i=389 then (388,1) else (0,0))))) else (if i<392 then (if i<391 then (if i=390 then (156,1) else (0,0)) else (if i=391 then (389,390) else (0,0))) else (if i<393 then (if i=392 then (391,1) else (0,0)) else (if i<394 then (if i=393 then (157,1) else (0,0)) else (if i=394 then (392,393) else (0,0))))))) else (if i<404 then (if i<399 then (if i<397 then (if i<396 then (if i=395 then (394,1) else (0,0)) else (if i=396 then (395,208) else (0,0))) else (if i<398 then (if i=397 then (396,1) else (0,0)) else (if i=398 then (397,211) else (0,0)))) else (if i<401 then (if i<400 then (if i=399 then (398,1) else (0,0)) else (if i=400 then (399,214) else (0,0))) else (if i<402 then (if i=401 then (400,1) else (0,0)) else (if i<403 then (if i=402 then (401,269) else (0,0)) else (if i=403 then (402,1) else (0,0)))))) else (if i<409 then (if i<406 then (if i<405 then (if i=404 then (403,217) else (0,0)) else (if i=405 then (404,1) else (0,0))) else (if i<407 then (if i=406 then (405,1) else (0,0)) else (if i<408 then (if i=407 then (406,368) else (0,0)) else (if i=408 then (174,12) else (0,0))))) else (if i<411 then (if i<410 then (if i=409 then (407,1) else (0,0)) else (if i=410 then (409,1) else (0,0))) else (if i<412 then (if i=411 then (408,1) else (0,0)) else (if i<413 then (if i=412 then (410,411) else (0,0)) else (if i=413 then (412,1) else (0,0)))))))) else (if i<433 then (if i<423 then (if i<418 then (if i<416 then (if i<415 then (if i=414 then (11,1) else (0,0)) else (if i=415 then (414,1) else (0,0))) else (if i<417 then (if i=416 then (69,415) else (0,0)) else (if i=417 then (11,2) else (0,0)))) else (if i<420 then (if i<419 then (if i=418 then (416,1) else (0,0)) else (if i=419 then (418,1) else (0,0))) else (if i<421 then (if i=420 then (417,1) else (0,0)) else (if i<422 then (if i=421 then (419,420) else (0,0)) else (if i=422 then (421,1) else (0,0)))))) else (if i<428 then (if i<425 then (if i<424 then (if i=423 then (98,81) else (0,0)) else (if i=424 then (422,1) else (0,0))) else (if i<426 then (if i=425 then (424,423) else (0,0)) else (if i<427 then (if i=426 then (54,1) else (0,0)) else (if i=427 then (426,415) else (0,0))))) else (if i<430 then (if i<429 then (if i=428 then (11,55) else (0,0)) else (if i=429 then (427,1) else (0,0))) else (if i<431 then (if i=430 then (429,1) else (0,0)) else (if i<432 then (if i=431 then (428,1) else (0,0)) else (if i=432 then (430,431) else (0,0))))))) else (if i<443 then (if i<438 then (if i<435 then (if i<434 then (if i=433 then (432,1) else (0,0)) else (if i=434 then (433,1) else (0,0))) else (if i<436 then (if i=435 then (56,1) else (0,0)) else (if i<437 then (if i=436 then (435,415) else (0,0)) else (if i=437 then (11,57) else (0,0))))) else (if i<440 then (if i<439 then (if i=438 then (436,1) else (0,0)) else (if i=439 then (438,1) else (0,0))) else (if i<441 then (if i=440 then (437,1) else (0,0)) else (if i<442 then (if i=441 then (439,440) else (0,0)) else (if i=442 then (441,1) else (0,0)))))) else (if i<448 then (if i<445 then (if i<444 then (if i=443 then (442,1) else (0,0)) else (if i=444 then (58,1) else (0,0))) else (if i<446 then (if i=445 then (444,415) else (0,0)) else (if i<447 then (if i=446 then (11,59) else (0,0)) else (if i=447 then (445,1) else (0,0))))) else (if i<450 then (if i<449 then (if i=448 then (447,1) else (0,0)) else (if i=449 then (446,1) else (0,0))) else (if i<451 then (if i=450 then (448,449) else (0,0)) else (if i<452 then (if i=451 then (450,1) else (0,0)) else (if i=452 then (451,1) else (0,0))))))))) else (if i<492 then (if i<472 then (if i<462 then (if i<457 then (if i<455 then (if i<454 then (if i=453 then (60,1) else (0,0)) else (if i=454 then (453,415) else (0,0))) else (if i<456 then (if i=455 then (11,61) else (0,0)) else (if i=456 then (454,1) else (0,0)))) else (if i<459 then (if i<458 then (if i=457 then (456,1) else (0,0)) else (if i=458 then (455,1) else (0,0))) else (if i<460 then (if i=459 then (457,458) else (0,0)) else (if i<461 then (if i=460 then (459,1) else (0,0)) else (if i=461 then (460,1) else (0,0)))))) else (if i<467 then (if i<464 then (if i<463 then (if i=462 then (13,1) else (0,0)) else (if i=463 then (462,1) else (0,0))) else (if i<465 then (if i=464 then (14,1) else (0,0)) else (if i<466 then (if i=465 then (463,464) else (0,0)) else (if i=466 then (465,1) else (0,0))))) else (if i<469 then (if i<468 then (if i=467 then (425,1) else (0,0)) else (if i=468 then (467,1) else (0,0))) else (if i<470 then (if i=469 then (434,1) else (0,0)) else (if i<471 then (if i=470 then (469,468) else (0,0)) else (if i=471 then (466,1) else (0,0))))))) else (if i<482 then (if i<477 then (if i<474 then (if i<473 then (if i=472 then (471,470) else (0,0)) else (if i=473 then (472,1) else (0,0))) else (if i<475 then (if i=474 then (473,463) else (0,0)) else (if i<476 then (if i=475 then (474,1) else (0,0)) else (if i=476 then (175,475) else (0,0))))) else (if i<479 then (if i<478 then (if i=477 then (476,1) else (0,0)) else (if i=478 then (12,1) else (0,0))) else (if i<480 then (if i=479 then (478,1) else (0,0)) else (if i<481 then (if i=480 then (461,1) else (0,0)) else (if i=481 then (480,479) else (0,0)))))) else (if i<487 then (if i<484 then (if i<483 then (if i=482 then (12,452) else (0,0)) else (if i=483 then (481,1) else (0,0))) else (if i<485 then (if i=484 then (483,1) else (0,0)) else (if i<486 then (if i=485 then (482,1) else (0,0)) else (if i=486 then (484,485) else (0,0))))) else (if i<489 then (if i<488 then (if i=487 then (486,1) else (0,0)) else (if i=488 then (62,1) else (0,0))) else (if i<490 then (if i=489 then (488,175) else (0,0)) else (if i<491 then (if i=490 then (48,487) else (0,0)) else (if i=491 then (489,1) else (0,0)))))))) else (if i<511 then (if i<501 then (if i<496 then (if i<494 then (if i<493 then (if i=492 then (491,1) else (0,0)) else (if i=493 then (490,1) else (0,0))) else (if i<495 then (if i=494 then (492,493) else (0,0)) else (if i=495 then (494,1) else (0,0)))) else (if i<498 then (if i<497 then (if i=496 then (477,1) else (0,0)) else (if i=497 then (496,1) else (0,0))) else (if i<499 then (if i=498 then (495,1) else (0,0)) else (if i<500 then (if i=499 then (498,497) else (0,0)) else (if i=500 then (477,10) else (0,0)))))) else (if i<506 then (if i<503 then (if i<502 then (if i=501 then (499,1) else (0,0)) else (if i=502 then (501,1) else (0,0))) else (if i<504 then (if i=503 then (500,1) else (0,0)) else (if i<505 then (if i=504 then (502,503) else (0,0)) else (if i=505 then (504,1) else (0,0))))) else (if i<508 then (if i<507 then (if i=506 then (472,13) else (0,0)) else (if i=507 then (506,1) else (0,0))) else (if i<509 then (if i=508 then (368,507) else (0,0)) else (if i<510 then (if i=509 then (508,1) else (0,0)) else (if i=510 then (472,14) else (0,0))))))) else (if i<521 then (if i<516 then (if i<513 then (if i<512 then (if i=511 then (443,472) else (0,0)) else (if i=512 then (510,1) else (0,0))) else (if i<514 then (if i=513 then (512,1) else (0,0)) else (if i<515 then (if i=514 then (511,1) else (0,0)) else (if i=515 then (513,514) else (0,0))))) else (if i<518 then (if i<517 then (if i=516 then (515,1) else (0,0)) else (if i=517 then (425,15) else (0,0))) else (if i<519 then (if i=518 then (473,1) else (0,0)) else (if i<520 then (if i=519 then (443,1) else (0,0)) else (if i=520 then (519,518) else (0,0)))))) else (if i<526 then (if i<523 then (if i<522 then (if i=521 then (517,1) else (0,0)) else (if i=522 then (521,1) else (0,0))) else (if i<524 then (if i=523 then (520,1) else (0,0)) else (if i<525 then (if i=524 then (522,523) else (0,0)) else (if i=525 then (524,1) else (0,0))))) else (if i<528 then (if i<527 then (if i=526 then (15,1) else (0,0)) else (if i=527 then (526,468) else (0,0))) else (if i<529 then (if i=528 then (425,16) else (0,0)) else (if i<530 then (if i=529 then (527,1) else (0,0)) else (if i=530 then (529,1) else (0,0)))))))))) else (if i<608 then (if i<569 then (if i<550 then (if i<540 then (if i<535 then (if i<533 then (if i<532 then (if i=531 then (528,1) else (0,0)) else (if i=532 then (530,531) else (0,0))) else (if i<534 then (if i=533 then (532,1) else (0,0)) else (if i=534 then (16,1) else (0,0)))) else (if i<537 then (if i<536 then (if i=535 then (534,468) else (0,0)) else (if i=536 then (425,17) else (0,0))) else (if i<538 then (if i=537 then (535,1) else (0,0)) else (if i<539 then (if i=538 then (537,1) else (0,0)) else (if i=539 then (536,1) else (0,0)))))) else (if i<545 then (if i<542 then (if i<541 then (if i=540 then (538,539) else (0,0)) else (if i=541 then (540,1) else (0,0))) else (if i<543 then (if i=542 then (452,1) else (0,0)) else (if i<544 then (if i=543 then (542,479) else (0,0)) else (if i=544 then (12,461) else (0,0))))) else (if i<547 then (if i<546 then (if i=545 then (543,1) else (0,0)) else (if i=546 then (545,1) else (0,0))) else (if i<548 then (if i=547 then (544,1) else (0,0)) else (if i<549 then (if i=548 then (546,547) else (0,0)) else (if i=549 then (548,1) else (0,0))))))) else (if i<559 then (if i<554 then (if i<552 then (if i<551 then (if i=550 then (549,1) else (0,0)) else (if i=551 then (550,518) else (0,0))) else (if i<553 then (if i=552 then (472,18) else (0,0)) else (if i=553 then (551,1) else (0,0)))) else (if i<556 then (if i<555 then (if i=554 then (553,1) else (0,0)) else (if i=555 then (552,1) else (0,0))) else (if i<557 then (if i=556 then (554,555) else (0,0)) else (if i<558 then (if i=557 then (556,1) else (0,0)) else (if i=558 then (464,1) else (0,0)))))) else (if i<564 then (if i<561 then (if i<560 then (if i=559 then (558,526) else (0,0)) else (if i=560 then (559,1) else (0,0))) else (if i<562 then (if i=561 then (560,1) else (0,0)) else (if i<563 then (if i=562 then (561,468) else (0,0)) else (if i=563 then (562,1) else (0,0))))) else (if i<566 then (if i<565 then (if i=564 then (368,563) else (0,0)) else (if i=565 then (564,1) else (0,0))) else (if i<567 then (if i=566 then (239,378) else (0,0)) else (if i<568 then (if i=567 then (566,1) else (0,0)) else (if i=568 then (567,184) else (0,0)))))))) else (if i<588 then (if i<578 then (if i<573 then (if i<571 then (if i<570 then (if i=569 then (568,1) else (0,0)) else (if i=570 then (569,330) else (0,0))) else (if i<572 then (if i=571 then (570,1) else (0,0)) else (if i=572 then (571,247) else (0,0)))) else (if i<575 then (if i<574 then (if i=573 then (572,1) else (0,0)) else (if i=574 then (573,390) else (0,0))) else (if i<576 then (if i=575 then (574,1) else (0,0)) else (if i<577 then (if i=576 then (575,393) else (0,0)) else (if i=577 then (576,1) else (0,0)))))) else (if i<583 then (if i<580 then (if i<579 then (if i=578 then (577,301) else (0,0)) else (if i=579 then (578,1) else (0,0))) else (if i<581 then (if i=580 then (579,199) else (0,0)) else (if i<582 then (if i=581 then (580,1) else (0,0)) else (if i=582 then (581,202) else (0,0))))) else (if i<585 then (if i<584 then (if i=583 then (582,1) else (0,0)) else (if i=584 then (583,259) else (0,0))) else (if i<586 then (if i=585 then (584,1) else (0,0)) else (if i<587 then (if i=586 then (585,262) else (0,0)) else (if i=587 then (586,1) else (0,0))))))) else (if i<598 then (if i<593 then (if i<590 then (if i<589 then (if i=588 then (587,205) else (0,0)) else (if i=589 then (588,1) else (0,0))) else (if i<591 then (if i=590 then (589,208) else (0,0)) else (if i<592 then (if i=591 then (590,1) else (0,0)) else (if i=592 then (591,211) else (0,0))))) else (if i<595 then (if i<594 then (if i=593 then (592,1) else (0,0)) else (if i=594 then (593,214) else (0,0))) else (if i<596 then (if i=595 then (594,1) else (0,0)) else (if i<597 then (if i=596 then (595,217) else (0,0)) else (if i=597 then (596,1) else (0,0)))))) else (if i<603 then (if i<600 then (if i<599 then (if i=598 then (597,1) else (0,0)) else (if i=599 then (598,368) else (0,0))) else (if i<601 then (if i=600 then (174,18) else (0,0)) else (if i<602 then (if i=601 then (599,1) else (0,0)) else (if i=602 then (601,1) else (0,0))))) else (if i<605 then (if i<604 then (if i=603 then (600,1) else (0,0)) else (if i=604 then (602,603) else (0,0))) else (if i<606 then (if i=605 then (604,1) else (0,0)) else (if i<607 then (if i=606 then (565,1) else (0,0)) else (if i=607 then (606,1) else (0,0))))))))) else (if i<647 then (if i<627 then (if i<617 then (if i<612 then (if i<610 then (if i<609 then (if i=608 then (605,1) else (0,0)) else (if i=609 then (608,607) else (0,0))) else (if i<611 then (if i=610 then (565,19) else (0,0)) else (if i=611 then (609,1) else (0,0)))) else (if i<614 then (if i<613 then (if i=612 then (611,1) else (0,0)) else (if i=613 then (610,1) else (0,0))) else (if i<615 then (if i=614 then (612,613) else (0,0)) else (if i<616 then (if i=615 then (614,1) else (0,0)) else (if i=616 then (469,558) else (0,0)))))) else (if i<622 then (if i<619 then (if i<618 then (if i=617 then (616,1) else (0,0)) else (if i=618 then (617,1) else (0,0))) else (if i<620 then (if i=619 then (618,526) else (0,0)) else (if i<621 then (if i=620 then (619,1) else (0,0)) else (if i=621 then (620,534) else (0,0))))) else (if i<624 then (if i<623 then (if i=622 then (621,1) else (0,0)) else (if i=623 then (17,1) else (0,0))) else (if i<625 then (if i=624 then (622,623) else (0,0)) else (if i<626 then (if i=625 then (624,1) else (0,0)) else (if i=626 then (625,1) else (0,0))))))) else (if i<637 then (if i<632 then (if i<629 then (if i<628 then (if i=627 then (626,468) else (0,0)) else (if i=628 then (623,1) else (0,0))) else (if i<630 then (if i=629 then (627,1) else (0,0)) else (if i<631 then (if i=630 then (629,628) else (0,0)) else (if i=631 then (542,558) else (0,0))))) else (if i<634 then (if i<633 then (if i=632 then (19,1) else (0,0)) else (if i=633 then (632,479) else (0,0))) else (if i<635 then (if i=634 then (12,631) else (0,0)) else (if i<636 then (if i=635 then (633,1) else (0,0)) else (if i=636 then (635,1) else (0,0)))))) else (if i<642 then (if i<639 then (if i<638 then (if i=637 then (634,1) else (0,0)) else (if i=638 then (636,637) else (0,0))) else (if i<640 then (if i=639 then (638,1) else (0,0)) else (if i<641 then (if i=640 then (629,1) else (0,0)) else (if i=641 then (628,640) else (0,0))))) else (if i<644 then (if i<643 then (if i=642 then (639,1) else (0,0)) else (if i=643 then (642,641) else (0,0))) else (if i<645 then (if i=644 then (480,558) else (0,0)) else (if i<646 then (if i=645 then (644,1) else (0,0)) else (if i=646 then (645,479) else (0,0)))))))) else (if i<666 then (if i<656 then (if i<651 then (if i<649 then (if i<648 then (if i=647 then (12,19) else (0,0)) else (if i=648 then (646,1) else (0,0))) else (if i<650 then (if i=649 then (648,1) else (0,0)) else (if i=650 then (647,1) else (0,0)))) else (if i<653 then (if i<652 then (if i=651 then (649,650) else (0,0)) else (if i=652 then (651,1) else (0,0))) else (if i<654 then (if i=653 then (652,1) else (0,0)) else (if i<655 then (if i=654 then (653,641) else (0,0)) else (if i=655 then (11,627) else (0,0)))))) else (if i<661 then (if i<658 then (if i<657 then (if i=656 then (22,1) else (0,0)) else (if i=657 then (656,1) else (0,0))) else (if i<659 then (if i=658 then (655,1) else (0,0)) else (if i<660 then (if i=659 then (657,658) else (0,0)) else (if i=660 then (659,1) else (0,0))))) else (if i<663 then (if i<662 then (if i=661 then (629,415) else (0,0)) else (if i=662 then (11,630) else (0,0))) else (if i<664 then (if i=663 then (29,1) else (0,0)) else (if i<665 then (if i=664 then (663,1) else (0,0)) else (if i=665 then (662,1) else (0,0))))))) else (if i<676 then (if i<671 then (if i<668 then (if i<667 then (if i=666 then (664,665) else (0,0)) else (if i=667 then (666,1) else (0,0))) else (if i<669 then (if i=668 then (630,1) else (0,0)) else (if i<670 then (if i=669 then (668,415) else (0,0)) else (if i=670 then (11,643) else (0,0))))) else (if i<673 then (if i<672 then (if i=671 then (36,1) else (0,0)) else (if i=672 then (671,1) else (0,0))) else (if i<674 then (if i=673 then (670,1) else (0,0)) else (if i<675 then (if i=674 then (672,673) else (0,0)) else (if i=675 then (674,1) else (0,0)))))) else (if i<681 then (if i<678 then (if i<677 then (if i=676 then (643,1) else (0,0)) else (if i=677 then (676,415) else (0,0))) else (if i<679 then (if i=678 then (11,654) else (0,0)) else (if i<680 then (if i=679 then (43,1) else (0,0)) else (if i=680 then (679,1) else (0,0))))) else (if i<683 then (if i<682 then (if i=681 then (678,1) else (0,0)) else (if i=682 then (680,681) else (0,0))) else (if i<684 then (if i=683 then (682,1) else (0,0)) else (if i<685 then (if i=684 then (654,1) else (0,0)) else (if i=685 then (684,415) else (0,0))))))))))))
def driver (i : Nat) : Nat :=
  (if i<25 then (if i<13 then (if i<7 then (if i<4 then (if i<3 then (if i=2 then 72 else 0) else (if i=3 then 2 else 0)) else (if i<5 then (if i=4 then 77 else 0) else (if i<6 then (if i=5 then 173 else 0) else (if i=6 then 237 else 0)))) else (if i<10 then (if i<8 then (if i=7 then 287 else 0) else (if i<9 then (if i=8 then 329 else 0) else (if i=9 then 367 else 0))) else (if i<11 then (if i=10 then 505 else 0) else (if i<12 then (if i=11 then 375 else 0) else (if i=12 then 413 else 0))))) else (if i<19 then (if i<16 then (if i<14 then (if i=13 then 509 else 0) else (if i<15 then (if i=14 then 516 else 0) else (if i=15 then 525 else 0))) else (if i<17 then (if i=16 then 533 else 0) else (if i<18 then (if i=17 then 541 else 0) else (if i=18 then 557 else 0)))) else (if i<22 then (if i<20 then (if i=19 then 615 else 0) else (if i<21 then (if i=20 then 63 else 0) else (if i=21 then 20 else 0))) else (if i<23 then (if i=22 then 21 else 0) else (if i<24 then (if i=23 then 660 else 0) else (if i=24 then 23 else 0)))))) else (if i<36 then (if i<30 then (if i<27 then (if i<26 then (if i=25 then 661 else 0) else (if i=26 then 25 else 0)) else (if i<28 then (if i=27 then 64 else 0) else (if i<29 then (if i=28 then 27 else 0) else (if i=29 then 28 else 0)))) else (if i<33 then (if i<31 then (if i=30 then 667 else 0) else (if i<32 then (if i=31 then 30 else 0) else (if i=32 then 669 else 0))) else (if i<34 then (if i=33 then 32 else 0) else (if i<35 then (if i=34 then 65 else 0) else (if i=35 then 34 else 0))))) else (if i<42 then (if i<39 then (if i<37 then (if i=36 then 35 else 0) else (if i<38 then (if i=37 then 675 else 0) else (if i=38 then 37 else 0))) else (if i<40 then (if i=39 then 677 else 0) else (if i<41 then (if i=40 then 39 else 0) else (if i=41 then 66 else 0)))) else (if i<45 then (if i<43 then (if i=42 then 41 else 0) else (if i<44 then (if i=43 then 42 else 0) else (if i=44 then 683 else 0))) else (if i<46 then (if i=45 then 44 else 0) else (if i<47 then (if i=46 then 685 else 0) else (if i=47 then 46 else 0)))))))

theorem constant (e : Env) : signal e 0 = false ∧ signal e 1 = true := ⟨rfl,rfl⟩
theorem input (e : Env) (i : Nat) (l : 2≤i) (h : i<67) : signal e i = e i := by
  rw [signal,if_pos h,if_neg (by omega)]


def Batch (P : Nat → Prop) (l u : Nat) := ∀ i : Nat, l≤i → i<u → P i
theorem cons {P l u} (h : P l) (b : Batch P (l+1) u) : Batch P l u := by
  intro i il ui
  by_cases e : i=l
  · exact e.symm ▸ h
  exact b i (by omega) ui
theorem empty {P u} : Batch P u u := by intro i il iu; omega
theorem glue {P l m u} (a : Batch P l m) (b : Batch P m u) : Batch P l u := by
  intro i il iu
  by_cases e : i<m
  · exact a _ il e
  exact b _ (by omega) iu

def equationsAt (e : Env) (i : Nat) := signal e i = gate (signal e (legs i).1) (signal e (legs i).2)
theorem equations67 (e : Env) : Batch (equationsAt e) 67 83 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations83 (e : Env) : Batch (equationsAt e) 83 99 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations99 (e : Env) : Batch (equationsAt e) 99 115 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations115 (e : Env) : Batch (equationsAt e) 115 131 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations131 (e : Env) : Batch (equationsAt e) 131 147 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations147 (e : Env) : Batch (equationsAt e) 147 163 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations163 (e : Env) : Batch (equationsAt e) 163 179 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations179 (e : Env) : Batch (equationsAt e) 179 195 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations195 (e : Env) : Batch (equationsAt e) 195 211 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations211 (e : Env) : Batch (equationsAt e) 211 227 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations227 (e : Env) : Batch (equationsAt e) 227 243 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations243 (e : Env) : Batch (equationsAt e) 243 259 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations259 (e : Env) : Batch (equationsAt e) 259 275 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations275 (e : Env) : Batch (equationsAt e) 275 291 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations291 (e : Env) : Batch (equationsAt e) 291 307 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations307 (e : Env) : Batch (equationsAt e) 307 323 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations323 (e : Env) : Batch (equationsAt e) 323 339 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations339 (e : Env) : Batch (equationsAt e) 339 355 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations355 (e : Env) : Batch (equationsAt e) 355 371 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations371 (e : Env) : Batch (equationsAt e) 371 387 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations387 (e : Env) : Batch (equationsAt e) 387 403 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations403 (e : Env) : Batch (equationsAt e) 403 419 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations419 (e : Env) : Batch (equationsAt e) 419 435 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations435 (e : Env) : Batch (equationsAt e) 435 451 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations451 (e : Env) : Batch (equationsAt e) 451 467 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations467 (e : Env) : Batch (equationsAt e) 467 483 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations483 (e : Env) : Batch (equationsAt e) 483 499 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations499 (e : Env) : Batch (equationsAt e) 499 515 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations515 (e : Env) : Batch (equationsAt e) 515 531 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations531 (e : Env) : Batch (equationsAt e) 531 547 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations547 (e : Env) : Batch (equationsAt e) 547 563 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations563 (e : Env) : Batch (equationsAt e) 563 579 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations579 (e : Env) : Batch (equationsAt e) 579 595 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations595 (e : Env) : Batch (equationsAt e) 595 611 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations611 (e : Env) : Batch (equationsAt e) 611 627 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations627 (e : Env) : Batch (equationsAt e) 627 643 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations643 (e : Env) : Batch (equationsAt e) 643 659 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations659 (e : Env) : Batch (equationsAt e) 659 675 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations675 (e : Env) : Batch (equationsAt e) 675 686 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem equations (e : Env) (i : Nat) (lo : 67≤i) (hi : i<686) : signal e i = gate (signal e (legs i).1) (signal e (legs i).2) :=
  (glue (equations67 e) (glue (equations83 e) (glue (equations99 e) (glue (equations115 e) (glue (equations131 e) (glue (equations147 e) (glue (equations163 e) (glue (equations179 e) (glue (equations195 e) (glue (equations211 e) (glue (equations227 e) (glue (equations243 e) (glue (equations259 e) (glue (equations275 e) (glue (equations291 e) (glue (equations307 e) (glue (equations323 e) (glue (equations339 e) (glue (equations355 e) (glue (equations371 e) (glue (equations387 e) (glue (equations403 e) (glue (equations419 e) (glue (equations435 e) (glue (equations451 e) (glue (equations467 e) (glue (equations483 e) (glue (equations499 e) (glue (equations515 e) (glue (equations531 e) (glue (equations547 e) (glue (equations563 e) (glue (equations579 e) (glue (equations595 e) (glue (equations611 e) (glue (equations627 e) (glue (equations643 e) (glue (equations659 e) (equations675 e))))))))))))))))))))))))))))))))))))))) i lo hi
def registersAt (e : Env) (i : Nat) := feedback e i = signal e (driver i)
theorem registers2 (e : Env) : Batch (registersAt e) 2 18 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem registers18 (e : Env) : Batch (registersAt e) 18 34 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem registers34 (e : Env) : Batch (registersAt e) 34 48 := by
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  refine cons (by rfl) ?_
  exact empty
theorem registers (e : Env) (i : Nat) (lo : 2≤i) (hi : i<48) : feedback e i = signal e (driver i) :=
  (glue (registers2 e) (glue (registers18 e) (registers34 e))) i lo hi
end CA.Board
