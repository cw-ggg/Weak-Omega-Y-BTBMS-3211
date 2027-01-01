import R5ZHistPrefixReach
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

variable {M : Menu}

theorem Reach.state (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (r : Reach A b D M F) :
    Current A b F ∧ Entrance A b F ∧ Ranked (A.length+1) F.cols ∧ Orderly (A.length+1) F ∧
      forest (closeLevel A.length b) ≤ F := by
  induction r with
  | start => exact ⟨start.entry,en,rank,ord,lowerMin start⟩
  | skip _ _ ih => exact ih
  | write _ w ih =>
    obtain ⟨o,e,g,y,m⟩ := ih
    obtain ⟨ch,en,_⟩ := e.advance start.host o w
    obtain ⟨p,u,n⟩ := w.step start.host o ch
    exact ⟨u,en,result_ranked start.host w o n ch g,resultOrder start.host o y w n,m.trans p.undo.grow.le⟩

/-- 只在实写前一刻的读入体查下层未撤门，且只查实写后能够匹配且投影严格增长的剩余门。 -/
def Pending (A : Stack) (b : Column) (D : Forest) :=
  ∀ (t : Patch) M, Reach A b D (t.fee::M) t.before → Write A b t → ∀ s ∈ M,
    ∀ P R V G, Draw A.length b s (t.result A.length) P R V →
      Closes (A ++ [b]) (project A.length V) G → forest P < G → Higher A b t.fee t.read s

theorem Reach.read (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (raw : ∀ s ∈ menu A.length D, Raw A b D s) (pend : Pending A b D)
    (r : Reach A b D M F) : ∀ s ∈ M, CanRead A b s F := by
  induction r with
  | start => exact fun _ m => rawRead start.host.sound start.entry en.shape ord.borders (menu_ok m) (raw _ m)
  | skip _ _ ih => exact fun _ m => ih _ (List.mem_cons_of_mem _ m)
  | @write t K a w _ =>
    intro s m
    obtain ⟨o,e,g,y,u⟩ := a.state start en rank ord
    obtain ⟨ch,en,_⟩ := e.advance start.host o w
    obtain ⟨_,cur,n⟩ := w.step start.host o ch
    have k := menu_ok (a.list.1 (List.mem_cons_of_mem _ m))
    by_cases hit : Matched A.length b s (t.result A.length)
    · obtain ⟨P,R,V,d⟩ := (resultOrder start.host o y w n).borders.draw k hit
      obtain ⟨G,c,_⟩ := projection_unique (A ++ [b]) A.length (d.formed cur.fit.1)
      rcases le_or_gt G (forest P) with low|gt
      · exact idle_read en.shape (.flat d c low)
      exact higherRead start.host o e g y u w ((List.pairwise_cons.mp a.list.2).1 _ m)
        k (pend t K a w s m P R V G d c gt)
    exact idle_read en.shape (.skip hit)

theorem rawDomain (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (raw : ∀ s ∈ menu A.length D, Raw A b D s) (pend : Pending A b D) :
    Domain A b (Reach A b D) := by
  refine ⟨fun _ _ _ r _ => r.read start en rank ord raw pend _ List.mem_cons_self,
    fun _ _ _ r _ t => .skip r t,?_⟩
  intro t K r o w
  exact ⟨((r.state start en rank ord).2.1.advance start.host o w).1,.write r w⟩

theorem rawTotal (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (raw : ∀ s ∈ menu A.length D, Raw A b D s) (pend : Pending A b D) :
    ∃ L, execute A b D = some L ∧ Finished A b D L :=
  total start (rawDomain start en rank ord raw pend) .start

/-- 一旦初表检验通过，任何失败都能定位到某次实写读入体上严格较高的原菜单项。 -/
theorem obstruction (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (raw : ∀ s ∈ menu A.length D, Raw A b D s) (fail : execute A b D = none) :
    ∃ (t : Patch) (M : Menu), Reach A b D (t.fee::M) t.before ∧ Write A b t ∧ ∃ s ∈ M, t.fee < s ∧
      (∃ P R V G, Draw A.length b s (t.result A.length) P R V ∧
        Closes (A ++ [b]) (project A.length V) G ∧ forest P < G) ∧
      let c := headColumn A.length (A.length+1) b t.fee
      (¬ Raw (A ++ [b]) c t.read s) ∨ (mark (priceRow A.length b) = none ∧
        rest (priceRow A.length b) s = [] ∧ pureTop (A.length+1) c t.read = some s ∧
        ∃ U a, s = U ++ [a] ∧ positivePure a = true) := by
  have no : ¬ Pending A b D := by
    intro p
    obtain ⟨_,e,_⟩ := rawTotal start en rank ord raw p
    rw [fail] at e;contradiction
  unfold Pending at no
  push Not at no
  obtain ⟨t,K,r,w,s,m,P,R,V,G,d,cl,g,bad⟩ := no
  refine ⟨t,K,r,w,s,m,(List.pairwise_cons.mp r.list.2).1 _ m,⟨P,R,V,G,d,cl,g⟩,?_⟩
  dsimp only
  by_cases old : Raw (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read s
  · right
    have z : mark (priceRow A.length b) = none := by
      by_contra a;exact bad (markedHigher (r.state start en rank ord).1 w old a)
    have e : rest (priceRow A.length b) s = [] := by
      by_contra y;exact bad ⟨old,fun t => (y t).elim⟩
    have p : pureTop (A.length+1) (headColumn A.length (A.length+1) b t.fee) t.read = some s := by
      by_contra y;exact bad ⟨old,fun _ => y⟩
    exact ⟨z,e,p,pureEnd p⟩
  exact .inl old
end R5Z.HistPrefix
