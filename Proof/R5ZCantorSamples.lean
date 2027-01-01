import R5ZCantorWindow
import R5ZConfirmed
/-! Each displayed forest is the literal second column, independently of the word. -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace R5Z.Cantor.Samples
open R5Translator (Succeeds success)
open Exchange (combined)

theorem older {p : R5Series.Figure.Data} (h : Succeeds Compare.reference p) :
    Succeeds combined p := success _ (Exchange.keeps h.1)

theorem window {p : R5Series.Figure.Data} (h : Succeeds Exchange.reference p) :
    Succeeds combined p := success _ ((R5Translator.Translation.merge_iff _ _ _ _).mpr (.inr h.1))

theorem pair_37 : Succeeds Exchange.reference ([1, 3, 2, 5],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  Pairs.result (k:=0) (j:=0) (by decide)

theorem pair_185 : Succeeds Exchange.reference ([1, 4, 2, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  Pairs.result (k:=1) (j:=0) (by decide)

theorem pair_186 : Succeeds Exchange.reference ([1, 4, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=1) (j:=1) (by decide)

theorem pair_996 : Succeeds Exchange.reference ([1, 5, 2, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  Pairs.result (k:=2) (j:=0) (by decide)

theorem pair_997 : Succeeds Exchange.reference ([1, 5, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=2) (j:=1) (by decide)

theorem pair_998 : Succeeds Exchange.reference ([1, 5, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=2) (j:=2) (by decide)

theorem pair_4519 : Succeeds Exchange.reference ([1, 6, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=3) (j:=1) (by decide)

theorem pair_4520 : Succeeds Exchange.reference ([1, 6, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=3) (j:=2) (by decide)

theorem pair_16445 : Succeeds Exchange.reference ([1, 7, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  Pairs.result (k:=4) (j:=2) (by decide)

theorem row_1 : Succeeds combined ([],.node []) :=
  older R5Z.Confirmed.row_1

theorem row_2 : Succeeds combined ([1],.node [[]]) :=
  older R5Z.Confirmed.row_2

theorem row_3 : Succeeds combined ([1, 1],.node [[],[]]) :=
  older R5Z.Confirmed.row_3

theorem row_4 : Succeeds combined ([1, 1, 1],.node [[],[],[]]) :=
  older R5Z.Confirmed.row_4

theorem row_5 : Succeeds combined ([1, 1, 1, 1],.node [[],[],[],[]]) :=
  older R5Z.Confirmed.row_5

theorem row_6 : Succeeds combined ([1, 2],.node [[],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_6

theorem row_7 : Succeeds combined ([1, 2, 1],.node [[],[(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_7

theorem row_8 : Succeeds combined ([1, 2, 1, 1],.node [[],[(0,.node [])],[],[]]) :=
  older R5Z.Confirmed.row_8

theorem row_9 : Succeeds combined ([1, 2, 1, 2],.node [[],[(0,.node [])],[],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_9

theorem row_10 : Succeeds combined ([1, 2, 2],.node [[],[(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_10

theorem row_11 : Succeeds combined ([1, 2, 2, 1],.node [[],[(0,.node [])],[(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_11

theorem row_12 : Succeeds combined ([1, 2, 2, 2],.node [[],[(0,.node [])],[(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_12

theorem row_13 : Succeeds combined ([1, 2, 3],.node [[],[(0,.node [])],[(1,.node [])]]) :=
  older R5Z.Confirmed.row_13

theorem row_14 : Succeeds combined ([1, 2, 3, 1],.node [[],[(0,.node [])],[(1,.node [])],[]]) :=
  older R5Z.Confirmed.row_14

theorem row_15 : Succeeds combined ([1, 2, 3, 2],.node [[],[(0,.node [])],[(1,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_15

theorem row_16 : Succeeds combined ([1, 2, 3, 3],.node [[],[(0,.node [])],[(1,.node [])],[(1,.node [])]]) :=
  older R5Z.Confirmed.row_16

theorem row_17 : Succeeds combined ([1, 2, 3, 4],.node [[],[(0,.node [])],[(1,.node [])],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_17

theorem row_18 : Succeeds combined ([1, 2, 4],.node [[],[(0,.node []),(0,.node [])]]) :=
  older R5Z.Confirmed.row_18

theorem row_19 : Succeeds combined ([1, 2, 4, 1],.node [[],[(0,.node []),(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_19

theorem row_20 : Succeeds combined ([1, 2, 4, 2],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_20

theorem row_21 : Succeeds combined ([1, 2, 4, 3],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])],[(2,.node []),(2,.node [])],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_21

theorem row_22 : Succeeds combined ([1, 2, 4, 4],.node [[],[(0,.node []),(0,.node [])],[(0,.node []),(0,.node [])]]) :=
  older R5Z.Confirmed.row_22

theorem row_23 : Succeeds combined ([1, 2, 4, 5],.node [[],[(0,.node []),(0,.node [])],[(1,.node [])]]) :=
  older R5Z.Confirmed.row_23

theorem row_24 : Succeeds combined ([1, 2, 4, 6],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(0,.node [])]]) :=
  older R5Z.Confirmed.row_24

theorem row_25 : Succeeds combined ([1, 2, 4, 7],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(1,.node [])]]) :=
  older R5Z.Confirmed.row_25

theorem row_26 : Succeeds combined ([1, 2, 4, 8],.node [[],[(0,.node []),(0,.node []),(0,.node [])]]) :=
  older R5Z.Confirmed.row_26

theorem row_27 : Succeeds combined ([1, 3],.node [[],[(0,.node [[(1,.node [])]])]]) :=
  older R5Z.Confirmed.row_27

theorem row_28 : Succeeds combined ([1, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[]]) :=
  older R5Z.Confirmed.row_28

theorem row_29 : Succeeds combined ([1, 3, 1, 1],.node [[],[(0,.node [[(1,.node [])]])],[],[]]) :=
  older R5Z.Confirmed.row_29

theorem row_30 : Succeeds combined ([1, 3, 1, 2],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_30

theorem row_31 : Succeeds combined ([1, 3, 1, 3],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_31

theorem row_32 : Succeeds combined ([1, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_32

theorem row_33 : Succeeds combined ([1, 3, 2, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_33

theorem row_34 : Succeeds combined ([1, 3, 2, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_34

theorem row_35 : Succeeds combined ([1, 3, 2, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_35

theorem row_36 : Succeeds combined ([1, 3, 2, 4],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  older R5Z.Confirmed.row_36

theorem row_37 : Succeeds combined ([1, 3, 2, 5],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  window pair_37

theorem row_38 : Succeeds combined ([1, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])]]) :=
  older R5Z.Confirmed.row_38

theorem row_39 : Succeeds combined ([1, 3, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[]]) :=
  older R5Z.Confirmed.row_39

theorem row_40 : Succeeds combined ([1, 3, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_40

theorem row_41 : Succeeds combined ([1, 3, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_41

theorem row_42 : Succeeds combined ([1, 3, 4],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])]]) :=
  older R5Z.Confirmed.row_42

theorem row_43 : Succeeds combined ([1, 3, 4, 1],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[]]) :=
  older R5Z.Confirmed.row_43

theorem row_44 : Succeeds combined ([1, 3, 4, 2],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_44

theorem row_174 : Succeeds combined ([1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  older R5Z.Confirmed.row_174

theorem row_175 : Succeeds combined ([1, 4, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  older R5Z.Confirmed.row_175

theorem row_176 : Succeeds combined ([1, 4, 1, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  older R5Z.Confirmed.row_176

theorem row_177 : Succeeds combined ([1, 4, 1, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_177

theorem row_178 : Succeeds combined ([1, 4, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_178

theorem row_179 : Succeeds combined ([1, 4, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_179

theorem row_180 : Succeeds combined ([1, 4, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_180

theorem row_181 : Succeeds combined ([1, 4, 2, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_181

theorem row_182 : Succeeds combined ([1, 4, 2, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_182

theorem row_183 : Succeeds combined ([1, 4, 2, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_183

theorem row_184 : Succeeds combined ([1, 4, 2, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  older R5Z.Confirmed.row_184

theorem row_185 : Succeeds combined ([1, 4, 2, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  window pair_185

theorem row_186 : Succeeds combined ([1, 4, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_186

theorem row_984 : Succeeds combined ([1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])]]) :=
  older R5Z.Confirmed.row_984

theorem row_985 : Succeeds combined ([1, 5, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[]]) :=
  older R5Z.Confirmed.row_985

theorem row_986 : Succeeds combined ([1, 5, 1, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[]]) :=
  older R5Z.Confirmed.row_986

theorem row_987 : Succeeds combined ([1, 5, 1, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_987

theorem row_988 : Succeeds combined ([1, 5, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_988

theorem row_989 : Succeeds combined ([1, 5, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_989

theorem row_990 : Succeeds combined ([1, 5, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_990

theorem row_991 : Succeeds combined ([1, 5, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_991

theorem row_992 : Succeeds combined ([1, 5, 2, 1],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[]]) :=
  older R5Z.Confirmed.row_992

theorem row_993 : Succeeds combined ([1, 5, 2, 2],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) :=
  older R5Z.Confirmed.row_993

theorem row_994 : Succeeds combined ([1, 5, 2, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) :=
  older R5Z.Confirmed.row_994

theorem row_995 : Succeeds combined ([1, 5, 2, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) :=
  older R5Z.Confirmed.row_995

theorem row_996 : Succeeds combined ([1, 5, 2, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) :=
  window pair_996

theorem row_997 : Succeeds combined ([1, 5, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_997

theorem row_998 : Succeeds combined ([1, 5, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_998

theorem row_4517 : Succeeds combined ([1, 6, 1, 4],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_4517

theorem row_4518 : Succeeds combined ([1, 6, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_4518

theorem row_4519 : Succeeds combined ([1, 6, 2, 6],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_4519

theorem row_4520 : Succeeds combined ([1, 6, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_4520

theorem row_16444 : Succeeds combined ([1, 7, 1, 5],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  older R5Z.Confirmed.row_16444

theorem row_16445 : Succeeds combined ([1, 7, 2, 7],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node []),(3,.node [])],[(3,.node []),(3,.node [])],[(3,.node [])]])]]) :=
  window pair_16445

end R5Z.Cantor.Samples
