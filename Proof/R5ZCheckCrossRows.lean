import R5ZCheckCrossCases

/-! y4.tsv 各交集行的原始配对。由 certificates.py 按行号生成。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace R5ZCheckCross
open Cases R5Translator

theorem row_1 : Succeeds unified ([],.node []) :=
  proved blank

theorem row_2 : Succeeds unified ([1],.node [[]]) :=
  proved (Cases.next blank)

theorem row_3 : Succeeds unified ([1,1],.node [[],[]]) :=
  proved (Cases.next (Cases.next blank))

theorem row_4 : Succeeds unified ([1,1,1],.node [[],[],[]]) :=
  proved (Cases.next (Cases.next (Cases.next blank)))

theorem row_5 : Succeeds unified ([1,1,1,1],.node [[],[],[],[]]) :=
  proved (Cases.next (Cases.next (Cases.next (Cases.next blank))))

theorem row_6 : Succeeds unified ([1,2],.node [[],[(0,.node [])]]) :=
  proved (ok capOne)

theorem row_7 : Succeeds unified ([1,2,1],.node [[],[(0,.node [])],[]]) :=
  proved (Cases.next (ok capOne))

theorem row_8 : Succeeds unified ([1,2,1,1],.node [[],[(0,.node [])],[],[]]) :=
  proved (Cases.next (Cases.next (ok capOne)))

theorem row_9 : Succeeds unified ([1,2,1,2],.node [[],[(0,.node [])],[],[(2,.node [])]]) :=
  proved (add capOne (ok capOne) (by unfold R5Global.Atom; decide) (by decide))

theorem row_10 : Succeeds unified ([1,2,2],.node [[],[(0,.node [])],[(0,.node [])]]) :=
  proved (ok (step capOne (by unfold R5Global.Atom; decide)))

theorem row_11 : Succeeds unified ([1,2,2,1],.node [[],[(0,.node [])],[(0,.node [])],[]]) :=
  proved (Cases.next (ok (step capOne (by unfold R5Global.Atom; decide))))

theorem row_12 : Succeeds unified ([1,2,2,2],.node [[],[(0,.node [])],[(0,.node [])],[(0,.node [])]]) :=
  proved (ok (step (step capOne (by unfold R5Global.Atom; decide)) (by unfold R5Global.Atom; decide)))

theorem row_174 : Succeeds unified ([1,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  proved (ok (seedAt 0))

theorem row_175 : Succeeds unified ([1,4,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  proved (Cases.next (ok (seedAt 0)))

theorem row_176 : Succeeds unified ([1,4,1,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  proved (Cases.next (Cases.next (ok (seedAt 0))))

theorem row_177 : Succeeds unified ([1,4,1,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  proved (add (seedAt 0) (ok capOne) (by unfold R5Global.Atom; decide) (by decide))

theorem row_179 : Succeeds unified ([1,4,1,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 0) (ok (seedAt 0)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_180 : Succeeds unified ([1,4,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  proved (ok (step (seedAt 0) (by unfold R5Global.Atom; decide)))

theorem row_181 : Succeeds unified ([1,4,2,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  proved (Cases.next (ok (step (seedAt 0) (by unfold R5Global.Atom; decide))))

theorem row_182 : Succeeds unified ([1,4,2,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  proved (ok (step (step (seedAt 0) (by unfold R5Global.Atom; decide)) (by unfold R5Global.Atom; decide)))

theorem row_183 : Succeeds unified ([1,4,2,3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  proved (ok (three (K:=0) (step (seedAt 0) (by unfold R5Global.Atom; decide)) (by decide) (by decide)))

theorem row_184 : Succeeds unified ([1,4,2,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  proved (ok (four (K:=0) (step (seedAt 0) (by unfold R5Global.Atom; decide)) (by decide) (by decide) (by decide)))

theorem row_186 : Succeeds unified ([1,4,2,6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (expandSeed 0))

theorem row_984 : Succeeds unified ([1,5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  proved (ok (seedAt 1))

theorem row_985 : Succeeds unified ([1,5,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  proved (Cases.next (ok (seedAt 1)))

theorem row_986 : Succeeds unified ([1,5,1,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  proved (Cases.next (Cases.next (ok (seedAt 1))))

theorem row_987 : Succeeds unified ([1,5,1,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  proved (add (seedAt 1) (ok capOne) (by unfold R5Global.Atom; decide) (by decide))

theorem row_989 : Succeeds unified ([1,5,1,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 1) (ok (seedAt 0)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_990 : Succeeds unified ([1,5,1,5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 1) (ok (seedAt 1)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_991 : Succeeds unified ([1,5,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  proved (ok (step (seedAt 1) (by unfold R5Global.Atom; decide)))

theorem row_992 : Succeeds unified ([1,5,2,1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  proved (Cases.next (ok (step (seedAt 1) (by unfold R5Global.Atom; decide))))

theorem row_993 : Succeeds unified ([1,5,2,2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  proved (ok (step (step (seedAt 1) (by unfold R5Global.Atom; decide)) (by unfold R5Global.Atom; decide)))

theorem row_994 : Succeeds unified ([1,5,2,3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  proved (ok (three (K:=1) (step (seedAt 1) (by unfold R5Global.Atom; decide)) (by decide) (by decide)))

theorem row_995 : Succeeds unified ([1,5,2,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  proved (ok (four (K:=1) (step (seedAt 1) (by unfold R5Global.Atom; decide)) (by decide) (by decide) (by decide)))

theorem row_997 : Succeeds unified ([1,5,2,6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (move (expandSeed 0) (by decide)))

theorem row_998 : Succeeds unified ([1,5,2,7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (expandSeed 1))

theorem row_4517 : Succeeds unified ([1,6,1,4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 2) (ok (seedAt 0)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_4518 : Succeeds unified ([1,6,1,5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 2) (ok (seedAt 1)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_4519 : Succeeds unified ([1,6,2,6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (move (move (expandSeed 0) (by decide)) (by decide)))

theorem row_4520 : Succeeds unified ([1,6,2,7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (move (expandSeed 1) (by decide)))

theorem row_16444 : Succeeds unified ([1,7,1,5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (add (seedAt 3) (ok (seedAt 1)) (by unfold R5Global.Atom; decide) (by decide))

theorem row_16445 : Succeeds unified ([1,7,2,7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  proved (ok (move (move (expandSeed 1) (by decide)) (by decide)))

end R5ZCheckCross
