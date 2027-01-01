import R5ZHistEntryNative
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o r : ColAddr}

/-- §2 的非空余串只查最后发送者。 -/
def LastB (E : Forest) : Prop := ∀ (c : ColAddr) k p o q, query E c k ≠ [] →
    GPath E c (query E c k) (cutStart E c k) p → c.resolve 0 p = some o →
    (parents E c)[k]? = some q → BT.g (Phys.row E o) (query E c k) = some q →
    tokens ((Phys.row E c).drop k) ≤ tokens (rest (Phys.row E o) (query E c k))

theorem remaining (v : CondV E) (u : GPath E r s x p) (t : GPath E r s x q) (l : q ≤ p) :
    GPath E r s p q := by
  induction u with
  | refl => exact t
  | tail _ e ih =>
    have y := edge_lt v e
    rcases (ih (l.trans y.le)).cases_head with eq|⟨z,g,h⟩
    · omega
    obtain ⟨a,f,b⟩ := (read_edge _ _ _ _ _).mp e
    obtain ⟨c,d,m⟩ := (read_edge _ _ _ _ _).mp g
    obtain rfl := Option.some.inj (f.symm.trans d)
    obtain rfl := Option.some.inj (b.symm.trans m)
    exact h

theorem LastB.route (path : Roads E) (h : LastB E) : PathB E := by
  intro r i p o ne up v res
  cases a : (Phys.row E r).drop i with
  | nil => exact nil_le_list _
  | cons u T =>
    have pay : (parents E r)[i]? = some u.1 := by
      rw [← parent_row,PhysBT.parent,← List.head?_drop,a];rfl
    have all := path.2.2.2 r (mem_colAddrs_of_parents pay) _ _ pay
    rw [query_eq] at all
    have l := (isUpward_iff_parents_D7.mp up).2.2 _ pay
    obtain ⟨q,e,t⟩ := (remaining path.1 v all l.le).cases_head.resolve_left l.ne'
    obtain ⟨c,d,g⟩ := (read_edge _ _ _ _ _).mp e
    obtain rfl := Option.some.inj (res.symm.trans d)
    rcases (path_le path.1 t).eq_or_lt with rfl|less
    · rw [← a];exact h _ _ _ _ _ ne v res pay g
    obtain ⟨b,k,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨U,y⟩ := List.head?_eq_some_iff.mp k
    rw [y,tokens_cons,tokens_cons]
    exact le_of_lt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl less)))

/-- 公用根仅用列序、实路、末发送者、附高首列、最高档和未撤保护档。 -/
theorem entrance (path : Roads E) (sib : SameFather E) (last : LastB E)
    (first : TopTwo E) (ends : Ends E) (st : StackAt E o A) (get : E.colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    InitialAt A b (Phys.body E o) ∧ ∃ L, execute A b (Phys.body E o) = some L ∧ Finished A b (Phys.body E o) L :=
  fromConditions path sib (last.route path) first ends st get pub surface
end R5Z.HistEntry
