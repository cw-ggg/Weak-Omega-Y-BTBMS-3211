import R5ZHistoryReconstruct
/-! 从原生实表直接提供两种旧界和目标位置核验。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w i : ℕ} {X A B U : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V G J E E' : Forest} {o y r d : ColAddr}

theorem actual_archive (std : IsStd E) (s0 : StackAt E y (A ++ [b]))
    (get : E.colAt y = some (headColumn A.length (A.length+1) b s))
    (high : V.cols <+: (Phys.body E y).cols) (old : y.resolve 0 x = some o)
    (steps : Undoes x (Phys.body E o) L) :
    Archive x (Phys.body E o) L A b s V := by
  constructor
  · intro U c J i v e
    obtain ⟨z,t,h,l,q⟩ := actual_place s0 get high v
    exact q.trans (source_history std t h (prefix_resolution (.inl old) s0 l) e steps)
  intro _ U c J i v e
  obtain ⟨z,t,h,l,q⟩ := actual_place s0 get high v
  rw [List.length_append,List.length_singleton] at l
  have k := q.trans (exits std t h l e).le
  obtain ⟨W,f⟩ := high
  exact ⟨W,by rw [f];exact k⟩

theorem actual_action (std : IsStd E) (s0 : StackAt E y (A ++ [b]))
    (get : E.colAt y = some (headColumn A.length (A.length+1) b s))
    (sub : V.cols <+: (Phys.body E y).cols) (er : Early A.length s)
    (n : Noninc s) (hi : two < s) (endPath : Closes (A ++ [b]) (project A.length V) G) :
    Action A b s V G := by
  have y := s0.sound (std_inL std).1 get
  exact ⟨sound_prefix y (List.prefix_append _ _),er,n,hi,Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 _) sub.subset,endPath⟩

theorem actual_recover (std : IsStd E) (s0 : StackAt E y (A ++ [b]))
    (get : E.colAt y = some (headColumn A.length (A.length+1) b s))
    (sub : V.cols <+: (Phys.body E y).cols) (er : Early A.length s)
    (n : Noninc s) (hi : two < s) (endPath : Closes (A ++ [b]) (project A.length V) G)
    (old : y.resolve 0 X.length = some o)
    (new : IsStd E') (t0 : StackAt E' d A) (win : E'.colAt d = some b)
    (partG : G.cols <+: (Phys.body E' d).cols) (o' : VisibleRoot d X.length r)
    (acc : Account X a (Phys.body E o) L (Phys.body E' r)) (pre : X ++ [a] <+: A ++ [b])
    (book : Booked X.length A.length s G L) (shield : Masks A b s V G)
    (v : Place (A ++ [b]).length G B c F) (e : Exit (A ++ [b] ++ B) c i X.length)
    (t : Needed (A ++ [b] ++ B) c i X.length) (k : Eligible X.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound X.length (Phys.body E o) L (A ++ [b] ++ B) c i F := by
  exact recover acc pre (actual_action std s0 get sub er n hi endPath) book
    (actual_archive std s0 get sub old acc.steps.undo)
    (actual_checks new t0 win partG o') shield v e t k

end R5Z.History
