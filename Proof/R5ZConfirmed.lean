import R5ZEntriesA
import R5ZEntriesB
import R5ZEntriesC
import R5ZEntriesD

/-! Literal pairs from the pinned y4 table. The input and output in each statement
are taken independently from the two columns, without calling the reference map. -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace R5Z.Confirmed

theorem row_1 : R5Translator.Succeeds R5Z.Compare.reference ([],.node []) :=
  R5Z.Compare.previous R5ZCheckCross.row_1

theorem row_2 : R5Translator.Succeeds R5Z.Compare.reference ([1],.node [[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_2

theorem row_3 : R5Translator.Succeeds R5Z.Compare.reference ([1, 1],.node [[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_3

theorem row_4 : R5Translator.Succeeds R5Z.Compare.reference ([1, 1, 1],.node [[],[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_4

theorem row_5 : R5Translator.Succeeds R5Z.Compare.reference ([1, 1, 1, 1],.node [[],[],[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_5

theorem row_6 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2],.node [[],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_6

theorem row_7 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 1],.node [[],[(0,.node [])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_7

theorem row_8 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 1, 1],.node [[],[(0,.node [])],[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_8

theorem row_9 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 1, 2],.node [[],[(0,.node [])],[],[(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_9

theorem row_10 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 2],.node [[],[(0,.node [])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_10

theorem row_11 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 2, 1],.node [[],[(0,.node [])],[(0,.node [])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_11

theorem row_12 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 2, 2],.node [[],[(0,.node [])],[(0,.node [])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_12

theorem row_13 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3],.node [[],[(0,.node [])],[(1,.node [])]]) :=
  R5Z.Entries.row_13

theorem row_14 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 1],.node [[],[(0,.node [])],[(1,.node [])],[]]) :=
  R5Z.Entries.row_14

theorem row_15 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 2],.node [[],[(0,.node [])],[(1,.node [])],[(0,.node [])]]) :=
  R5Z.Entries.row_15

theorem row_16 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 3],.node [[],[(0,.node [])],[(1,.node [])],[(1,.node [])]]) :=
  R5Z.Entries.row_16

theorem row_17 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 4],.node [[],[(0,.node [])],[(1,.node [])],[(2,.node [])]]) :=
  R5Z.Entries.row_17

theorem row_18 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4],.node [[],[(0,.node []),(0,.node [])]]) :=
  R5Z.Entries.row_18

theorem row_19 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 1],.node [[],[(0,.node []),(0,.node [])],[]]) :=
  R5Z.Entries.row_19

theorem row_20 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 2],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])]]) :=
  R5Z.Entries.row_20

theorem row_21 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 3],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])],[(2,.node []),(2,.node [])],[(2,.node [])]]) :=
  R5Z.Entries.row_21

theorem row_22 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 4],.node [[],[(0,.node []),(0,.node [])],[(0,.node []),(0,.node [])]]) :=
  R5Z.Entries.row_22

theorem row_23 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 5],.node [[],[(0,.node []),(0,.node [])],[(1,.node [])]]) :=
  R5Z.Entries.row_23

theorem row_24 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 6],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(0,.node [])]]) :=
  R5Z.Entries.row_24

theorem row_25 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 7],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(1,.node [])]]) :=
  R5Z.Entries.row_25

theorem row_26 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 8],.node [[],[(0,.node []),(0,.node []),(0,.node [])]]) :=
  R5Z.Entries.row_26

theorem row_27 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3],.node [[],[(0,.node [[(1,.node [])]])]]) :=
  R5Z.Entries.row_27

theorem row_28 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[]]) :=
  R5Z.Entries.row_28

theorem row_29 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 1],.node [[],[(0,.node [[(1,.node [])]])],[],[]]) :=
  R5Z.Entries.row_29

theorem row_30 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 2],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [])]]) :=
  R5Z.Entries.row_30

theorem row_31 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 3],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Entries.row_31

theorem row_32 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])]]) :=
  R5Z.Entries.row_32

theorem row_33 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[]]) :=
  R5Z.Entries.row_33

theorem row_34 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  R5Z.Entries.row_34

theorem row_35 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  R5Z.Entries.row_35

theorem row_36 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 4],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  R5Z.Entries.row_36

theorem row_37 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 5],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Entries.row_37

theorem row_38 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])]]) :=
  R5Z.Entries.row_38

theorem row_39 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[]]) :=
  R5Z.Entries.row_39

theorem row_40 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [])]]) :=
  R5Z.Entries.row_40

theorem row_41 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [[(3,.node [])]])]]) :=
  R5Z.Entries.row_41

theorem row_42 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])]]) :=
  R5Z.Entries.row_42

theorem row_43 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4, 1],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[]]) :=
  R5Z.Entries.row_43

theorem row_44 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4, 2],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[(0,.node [])]]) :=
  R5Z.Entries.row_44

theorem row_174 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_174

theorem row_175 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_175

theorem row_176 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_176

theorem row_177 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_177

theorem row_178 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Entries.row_178

theorem row_179 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_179

theorem row_180 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_180

theorem row_181 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_181

theorem row_182 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_182

theorem row_183 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_183

theorem row_184 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_184

theorem row_186 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_186

theorem row_984 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_984

theorem row_985 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_985

theorem row_986 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_986

theorem row_987 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_987

theorem row_988 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Entries.row_988

theorem row_989 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_989

theorem row_990 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_990

theorem row_991 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_991

theorem row_992 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_992

theorem row_993 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_993

theorem row_994 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_994

theorem row_995 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_995

theorem row_997 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_997

theorem row_998 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_998

theorem row_4517 : R5Translator.Succeeds R5Z.Compare.reference ([1, 6, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_4517

theorem row_4518 : R5Translator.Succeeds R5Z.Compare.reference ([1, 6, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_4518

theorem row_4519 : R5Translator.Succeeds R5Z.Compare.reference ([1, 6, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_4519

theorem row_4520 : R5Translator.Succeeds R5Z.Compare.reference ([1, 6, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_4520

theorem row_16444 : R5Translator.Succeeds R5Z.Compare.reference ([1, 7, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_16444

theorem row_16445 : R5Translator.Succeeds R5Z.Compare.reference ([1, 7, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  R5Z.Compare.previous R5ZCheckCross.row_16445

end R5Z.Confirmed
