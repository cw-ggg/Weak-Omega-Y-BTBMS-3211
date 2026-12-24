import R5KProgramSplice

/-! Primitive recursiveness on arbitrary raw expressions and lists, including failures. -/
set_option autoImplicit false
namespace R5KProgram
open TBMS.Native TBMSY.BTBMS.NER R5WCode

theorem pr_fs : Primrec₂ Raw.fs :=
  .mk ((pr_run pr_splice).comp (((Primrec.const 0).pair Primrec.fst).pair Primrec.snd))

theorem pr_walk : Primrec₂ Raw.walk := pr_walk_of_fs pr_fs

end R5KProgram
