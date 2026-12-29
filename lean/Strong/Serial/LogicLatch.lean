import LogicDecode
namespace CA.SerialLine.Logic
open Rule54Lean Tag SourceMachine
open Stream15.Serial (Timer)
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

private theorem quiet (a : Chip) (v b : Bool) (eq : a.timer.commandOut v = some b) :
    a.listen = false ∧ decide (a.timer.phase.val=8) = b := by
  unfold Timer.commandOut at eq
  split at eq
  · rename_i cond
    simp only [Option.some.injEq] at eq
    refine ⟨?_,eq⟩
    rw [Chip.listen,decide_eq_false (show ¬a.timer.phase.val=3 by omega),
      decide_eq_false (show ¬a.timer.phase.val=5 by omega)]
    simp
  · contradiction

theorem latched (a : Chip) (e l v : Bool) :
    latch (bus a e l v) = packed (a.next e v) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,_,_,_,p8,_,_⟩ := ring_ok a e l v
  obtain ⟨_,q0,q1,q2,q3,move,w⟩ := rom_ok a e l v
  obtain ⟨halt,go,sample,_⟩ := edges a e l v
  -- Expand the fan-in of each register up to the decoded ring, ROM
  -- and control signals. The remaining Boolean equations are local to
  -- the current instruction or the sampled tape field.
  simp only [latch,v11,v12,v13,v55,v56,v57,v76,v77,v78,v79,v80,v81,v100,v101,v102,v103,v104,v117,
    v118,v119,v120,v121,v132,v133,v134,v135,v136,v149,v150,v151,v152,v153,v154,v155,v156,v157,
    v158,v166,v167,v168,v169,v170,v171,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,
    v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,
    v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,
    v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,
    v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v271,v272,v273,
    v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v290,v291,v292,
    v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,
    v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,
    v329,v330,v331,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,
    andNot,
    r0,r1,r2,r3,r4,r5,p8,q0,q1,q2,q3,move,w,halt,go,sample]
  clear r0 r1 r2 r3 r4 r5 p8 q0 q1 q2 q3 move w halt go sample
  simp only [packed,bus,Chip.halt,Chip.next,rom]
  rcases Option.eq_none_or_eq_some (a.timer.commandOut v) with now|⟨b,now⟩
  · simp only [now]
    cases lsn : a.listen <;>
      simp [Chip.work,lsn,Chip.pipeNext,Data.sent,Data.sample,Stream15.Serial.Timer.next,
        show (3:Fin 5).val=3 from rfl, show (4:Fin 5).val=4 from rfl]
    all_goals repeat' first | apply And.intro | grind only
  · obtain ⟨lsn,p⟩ := quiet _ _ _ now
    simp only [now]
    cases stop : a.data.stopped <;> cases op : u15 a.data.q a.data.scan <;>
      simp [Chip.work,lsn,p,Data.launch,stop,op,Stream15.Serial.Timer.next]
    all_goals repeat' first | apply And.intro | grind only

#print axioms latched
end CA.SerialLine.Logic
