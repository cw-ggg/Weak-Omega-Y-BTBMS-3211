import R5SeriesSocket

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Socket
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5WReselectReview (Cut below)
open R5PointAnchor
open R5TriProbe (R)
noncomputable section
variable {u v : ℕ} {x y t : Cut} {a : Expr} {cs : List Column}

def out (cs : List Column) (v : ℕ) (s : Expr) := Expr.ofColumns (run cs v s)

theorem listed (x : Expr) : Expr.ofColumns x.columns = x := by apply cols_inj;rw [TBMSY.Band.list_columns]

theorem out_cols : (out cs v a).columns = run cs v a := TBMSY.Band.list_columns _

theorem out_snoc (a : Expr) (c : Column) (cs : List Column) (v : ℕ) :
    out cs v (a.snoc c) = (out cs v a).snoc (port v cs.length c) := by
  apply cols_inj;rw [Expr.columns,out_cols,out_cols,run,run,Expr.columns,List.map_append];simp

theorem out_live (z : Live (code x)) : Live (out cs v (code x)) := by
  obtain ⟨s,c,u,t,d⟩ := z
  rw [d,out_snoc,port,if_neg (by simp),Exit.column]
  exact ⟨_,_,_,_,rfl⟩

theorem out_step (h : v < cs.length) (z : Live (code x)) (n : ℕ) :
    Raw.fs (out cs v (code x)) n = some (out cs v (code (child x n))) := by
  have t := fs_run (a:=Expr.ofColumns cs) (v:=v) (by rw [TBMSY.Band.list_columns];exact h) z n
  rw [TBMSY.Band.list_columns] at t;exact t

theorem step (h : v < cs.length) (z : Live (code x)) (eq : code y = out cs v (code x)) (n : ℕ) :
    code (child y n) = out cs v (code (child x n)) := by
  apply next_code;rw [eq];exact out_step h z n

theorem realized (h : v < cs.length) (z : Live (code x)) (eq : code y = out cs v (code x))
    (l : R t < R x) : ∃ b, R b < R y ∧ code b = out cs v (code t) := by
  obtain ⟨n,v'⟩ := cofinal l
  have walk {k : Cut} (s : R t ≤ R k) (g : Generated (out cs v (code k))) :
      R4Prefix.Path (out cs v (code t)) (out cs v (code k)) := by
    induction k using R5WEqualityWindow.orderF.wf.induction with
    | h k ih =>
      rcases s.eq_or_lt with same|lt
      · have q : t = k := by
          letI := R5WEqualityWindow.orderF
          apply Ordinal.typein_injective below;rw [← R5TriProbe.position,← R5TriProbe.position,same]
        subst t;exact .refl
      have ne : code k ≠ .nil := fun e => by rw [rank_nil e] at lt; exact (not_lt_of_ge bot_le) lt
      obtain ⟨m,l⟩ := cofinal lt
      have p : R4Prefix.Path (out cs v (code (child k m))) (out cs v (code k)) := by
        rcases split_word (code k) with blank|⟨c,last⟩|h
        · contradiction
        · apply R4Prefix.columns g
          rw [drop _ last,last,out_snoc,Expr.columns]
          exact List.prefix_append _ _
        exact .single ⟨(out_live h).ne,m,out_step (by assumption) h m⟩
      exact (ih _ (prior ne _) l (R4Prefix.generated g p)).trans p
  have u := walk v' (by rw [← step h z eq n];exact gen _)
  rw [← step h z eq n] at u
  obtain ⟨b,r,c⟩ := of_path u
  have g := out_live (v:=v) (cs:=cs) z
  rw [← eq] at g
  exact ⟨b,c.trans_lt (smaller g.ne _),r⟩

theorem full (b : Ready (code x).columns) (v d : ℕ) :
    (code x).columns.map (port v d) = bare (v+1) :: (code x).columns.tail.map (raiseColumn 1 d) := by
  have q := Ord.exit_move _ b d
  rw [Exit.cols] at q
  obtain ⟨_,cs,r,u⟩ := b
  rw [r,List.map_cons,List.tail_cons] at q ⊢
  rw [port_nil,← (List.cons.inj q).2]
  apply congrArg (List.cons _)
  apply List.map_congr_left;intro c m
  have ne : c ≠ .nil := by intro e;subst c;have z := u _ m 0 2 (by decide);contradiction
  exact if_neg ne

end
end R5Series.Socket
