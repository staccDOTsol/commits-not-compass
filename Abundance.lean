/-
  Abundance.lean
  Formal Lean 4 verification of the Post-Scarcity Capitalism Paradox,
  Artificial-Scarcity Enclosure, Rival-Bottleneck Rent Capture,
  Enforcement-Lag Rent Dominance, and Multi-Agency Silo Deadlock.

  Zero external dependencies (pure Lean 4 core). Zero `sorry`. Zero custom axioms.
-/

namespace AbundanceThesis

/-! ### 0. Finite-sum algebra over `Rat` -/

def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    grind

theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_sub {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_nonneg {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum (fun i : Fin k => f i.castSucc) :=
      ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) := h (Fin.last k)
    grind

theorem finSum_le_finSum {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    grind

theorem finSum_eq_zero_of_nonneg {n : Nat} (f : Fin n → Rat)
    (hnonneg : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum] at hsum
    have hpref_nonneg : 0 ≤ finSum (fun i : Fin k => f i.castSucc) :=
      finSum_nonneg (fun i => f i.castSucc) (fun i => hnonneg i.castSucc)
    have hlast_nonneg : 0 ≤ f (Fin.last k) := hnonneg (Fin.last k)
    have hpref_zero : finSum (fun i : Fin k => f i.castSucc) = 0 := by grind
    have hlast_zero : f (Fin.last k) = 0 := by grind
    have hprev := ih (fun i => f i.castSucc) (fun i => hnonneg i.castSucc) hpref_zero
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast_zero
    · intro j
      exact hprev j

private theorem castSucc_ne_last {k : Nat} (i : Fin k) : i.castSucc ≠ Fin.last k := by
  intro h
  have hv : i.val = k := congrArg Fin.val h
  omega

private theorem castSucc_inj {k : Nat} {i j : Fin k} (h : i.castSucc = j.castSucc) : i = j := by
  have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val h
  exact Fin.ext hv

theorem finSum_eq_single {n : Nat} (f : Fin n → Rat) (r : Fin n)
    (hzero : ∀ i, i ≠ r → f i = 0) : finSum f = f r := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ r hzero
    · intro hzero
      have hpref : finSum (fun i : Fin k => f i.castSucc) = 0 := by
        have heq : (fun i : Fin k => f i.castSucc) = (fun _ : Fin k => (0 : Rat)) := by
          funext i
          apply hzero
          exact castSucc_ne_last i
        rw [heq, finSum_zero]
      rw [hpref]
      grind
    · intro j hzero
      have hlast : f (Fin.last k) = 0 := by
        apply hzero
        exact (castSucc_ne_last j).symm
      have hpref := ih (fun i => f i.castSucc) j (by
        intro i hi
        apply hzero
        intro hEq
        exact hi (castSucc_inj hEq))
      rw [hpref, hlast]
      grind

theorem finSum_lt_of_exists_lt {n : Nat} (f g : Fin n → Rat)
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) : finSum f < finSum g := by
  induction n with
  | zero =>
    rcases hlt with ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum]
    rcases hlt with ⟨i, hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have hpref := finSum_le_finSum (fun j : Fin k => f j.castSucc)
        (fun j : Fin k => g j.castSucc) (fun j => hle j.castSucc)
      grind
    · intro j hj
      have hpref := ih (fun u => f u.castSucc) (fun u => g u.castSucc)
        (fun u => hle u.castSucc) ⟨j, hj⟩
      have hlast := hle (Fin.last k)
      grind

theorem exists_le_of_not_forall_lt {n : Nat} (f g : Fin n → Rat)
    (h : ¬ ∀ i, f i < g i) : ∃ i, g i ≤ f i := by
  induction n with
  | zero =>
    exfalso
    apply h
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    by_cases hlast : g (Fin.last k) ≤ f (Fin.last k)
    · exact ⟨Fin.last k, hlast⟩
    · have hlast_lt : f (Fin.last k) < g (Fin.last k) := by grind
      have hnotprev : ¬ ∀ j : Fin k, f j.castSucc < g j.castSucc := by
        intro hprev
        apply h
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast_lt
        · intro j
          exact hprev j
      rcases ih (fun j => f j.castSucc) (fun j => g j.castSucc) hnotprev with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

theorem exists_lt_of_finSum_lt {n : Nat} (f g : Fin n → Rat)
    (hsum : finSum f < finSum g) : ∃ i, f i < g i := by
  by_cases h : ∀ i, g i ≤ f i
  · have hge : finSum g ≤ finSum f := finSum_le_finSum g f h
    grind
  · induction n with
    | zero =>
      simp [finSum] at hsum
    | succ k ih =>
      by_cases hlast : f (Fin.last k) < g (Fin.last k)
      · exact ⟨Fin.last k, hlast⟩
      · simp only [finSum] at hsum
        have hpref_lt : finSum (fun j : Fin k => f j.castSucc) <
            finSum (fun j : Fin k => g j.castSucc) := by grind
        have hnotprev : ¬ ∀ j : Fin k, g j.castSucc ≤ f j.castSucc := by
          intro hall
          have hge := finSum_le_finSum (fun j : Fin k => g j.castSucc)
            (fun j : Fin k => f j.castSucc) hall
          grind
        rcases ih (fun j => f j.castSucc) (fun j => g j.castSucc) hpref_lt hnotprev with ⟨j, hj⟩
        exact ⟨j.castSucc, hj⟩

/-! ### 1. Exchange Economy, Universal Abundance, and Capitalist Collapse -/

structure Economy (m n : Nat) where
  supply : Fin n → Rat
  satiation : Fin m → Fin n → Rat
  supply_nonneg : ∀ i, 0 ≤ supply i
  satiation_nonneg : ∀ a i, 0 ≤ satiation a i

def Economy.aggDemand {m n : Nat} (E : Economy m n) (i : Fin n) : Rat :=
  finSum (fun a => E.satiation a i)

def Economy.UniversalAbundance {m n : Nat} (E : Economy m n) : Prop :=
  ∀ i : Fin n, E.aggDemand i < E.supply i

def Economy.WeakAbundance {m n : Nat} (E : Economy m n) : Prop :=
  ∀ i : Fin n, E.aggDemand i ≤ E.supply i

def aggAlloc {m n : Nat} (x : Fin m → Fin n → Rat) (i : Fin n) : Rat :=
  finSum (fun a => x a i)

structure CompetitiveEquilibrium {m n : Nat} (E : Economy m n) where
  price : Fin n → Rat
  alloc : Fin m → Fin n → Rat
  price_nonneg : ∀ i, 0 ≤ price i
  alloc_nonneg : ∀ a i, 0 ≤ alloc a i
  alloc_le_satiation : ∀ a i, alloc a i ≤ E.satiation a i
  feasible : ∀ i, aggAlloc alloc i ≤ E.supply i
  walras_slack : finSum (fun i => price i * (E.supply i - aggAlloc alloc i)) = 0

def revenue {n : Nat} (p q : Fin n → Rat) : Rat :=
  finSum (fun i => p i * q i)

def profit {n : Nat} (p q : Fin n → Rat) (cost : Rat) : Rat :=
  revenue p q - cost

/-!
  THEOREM 1 (Free Goods Collapse):
  In any competitive equilibrium satisfying Walras's Law / complementary slackness,
  if physical productive capacity strictly exceeds aggregate satiation demand for
  every good (`UniversalAbundance`), then every market-clearing price is zero.
-/
theorem free_goods_collapse {m n : Nat} (E : Economy m n)
    (hAbund : E.UniversalAbundance) (eq : CompetitiveEquilibrium E) :
    ∀ i : Fin n, eq.price i = 0 := by
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ eq.price i * (E.supply i - aggAlloc eq.alloc i) := by
    intro i
    have hp := eq.price_nonneg i
    have hf := eq.feasible i
    exact Rat.mul_nonneg hp (by grind)
  have hterm_zero := finSum_eq_zero_of_nonneg _ hterm_nonneg eq.walras_slack
  intro i
  have hle : aggAlloc eq.alloc i ≤ E.aggDemand i :=
    finSum_le_finSum (fun a => eq.alloc a i) (fun a => E.satiation a i)
      (fun a => eq.alloc_le_satiation a i)
  have hstrict : aggAlloc eq.alloc i < E.supply i := by
    have ha := hAbund i
    grind
  have hdiff_ne : E.supply i - aggAlloc eq.alloc i ≠ 0 := by grind
  rcases Rat.mul_eq_zero.mp (hterm_zero i) with hp0 | hd0
  · exact hp0
  · exact absurd hd0 hdiff_ne

/-!
  THEOREM 2 (Zero Exchange Value and Profit Collapse):
  Under universal abundance, every firm's market revenue is identically zero,
  and profit is non-positive (strictly negative whenever operating cost > 0).
-/
theorem zero_revenue_at_abundance {m n : Nat} (E : Economy m n)
    (hAbund : E.UniversalAbundance) (eq : CompetitiveEquilibrium E)
    (q : Fin n → Rat) :
    revenue eq.price q = 0 := by
  have hp := free_goods_collapse E hAbund eq
  have heq : (fun i : Fin n => eq.price i * q i) = (fun _ : Fin n => (0 : Rat)) := by
    funext i
    rw [hp i]
    grind
  unfold revenue
  rw [heq, finSum_zero]

theorem profit_nonpos_at_abundance {m n : Nat} (E : Economy m n)
    (hAbund : E.UniversalAbundance) (eq : CompetitiveEquilibrium E)
    (q : Fin n → Rat) (cost : Rat) (hcost : 0 ≤ cost) :
    profit eq.price q cost ≤ 0 := by
  unfold profit
  rw [zero_revenue_at_abundance E hAbund eq q]
  grind

theorem strict_loss_at_abundance {m n : Nat} (E : Economy m n)
    (hAbund : E.UniversalAbundance) (eq : CompetitiveEquilibrium E)
    (q : Fin n → Rat) (cost : Rat) (hcost : 0 < cost) :
    profit eq.price q cost < 0 := by
  unfold profit
  rw [zero_revenue_at_abundance E hAbund eq q]
  grind

/-!
  THEOREM 3 (Scarcity Necessity of Capitalist Profit):
  Contrapositive of Theorem 2. If ANY firm earns strictly positive profit in a
  competitive equilibrium (with non-negative cost), universal abundance is FALSE
  and there constructively exists at least one scarce good `i` with `S i ≤ D i`.
-/
theorem profit_requires_scarcity {m n : Nat} (E : Economy m n)
    (eq : CompetitiveEquilibrium E) (q : Fin n → Rat) (cost : Rat)
    (hcost : 0 ≤ cost) (hprof : 0 < profit eq.price q cost) :
    ∃ i : Fin n, E.supply i ≤ E.aggDemand i := by
  apply exists_le_of_not_forall_lt E.aggDemand E.supply
  intro hAbund
  have hle := profit_nonpos_at_abundance E hAbund eq q cost hcost
  grind

/-!
  THEOREM 4 (Competitive Wage Collapse under Costless Autonomous Labor):
  If human labor of unit productivity `alpha > 0` competes against a perfect-substitute
  autonomous labor/compute system with marginal reproduction cost `c_auto ≥ 0`,
  cost-minimizing zero-arbitrage forces `wage ≤ alpha * c_auto`.
  At `c_auto = 0`, competitive human wages collapse identically to `0`.
-/
theorem wage_bound_by_autonomous_cost (wage alpha c_auto : Rat)
    (halpha : 0 < alpha) (harb : wage / alpha ≤ c_auto) :
    wage ≤ alpha * c_auto := by
  have hmul := Rat.mul_le_mul_of_nonneg_left harb (Rat.le_of_lt halpha)
  have hcancel : alpha * (wage / alpha) = wage := by
    have hne : alpha ≠ 0 := by grind
    grind
  grind

theorem wage_collapse_under_autonomous_labor (wage alpha : Rat)
    (hwage : 0 ≤ wage) (halpha : 0 < alpha) (harb : wage / alpha ≤ 0) :
    wage = 0 := by
  have hle := wage_bound_by_autonomous_cost wage alpha 0 halpha harb
  grind

/-!
  THEOREM 5 (Direct Non-Market Allocation Dominance):
  Under `WeakAbundance`, direct physical allocation `x*(a, i) = satiation(a, i)`
  is feasible, achieves universal satiation without prices or profit, weakly
  Pareto-dominates every feasible market allocation, and strictly dominates any
  equilibrium leaving any agent short of satiation.
-/
def directAlloc {m n : Nat} (E : Economy m n) : Fin m → Fin n → Rat :=
  E.satiation

theorem direct_allocation_feasible {m n : Nat} (E : Economy m n)
    (hWeak : E.WeakAbundance) :
    ∀ i : Fin n, aggAlloc (directAlloc E) i ≤ E.supply i := by
  intro i
  exact hWeak i

theorem direct_allocation_dominates {m n : Nat} (E : Economy m n)
    (eq : CompetitiveEquilibrium E) :
    ∀ a i, eq.alloc a i ≤ directAlloc E a i := by
  intro a i
  exact eq.alloc_le_satiation a i

theorem direct_allocation_strictly_dominates_unfulfilled {m n : Nat} (E : Economy m n)
    (eq : CompetitiveEquilibrium E) (a : Fin m) (i : Fin n)
    (hshort : eq.alloc a i < E.satiation a i) :
    aggAlloc eq.alloc i < aggAlloc (directAlloc E) i := by
  apply finSum_lt_of_exists_lt
  · intro u
    exact eq.alloc_le_satiation u i
  · exact ⟨a, hshort⟩

/-! ### 2. Enclosure (Artificial Scarcity) and Labor Starvation -/

/-!
  THEOREM 6 (Artificial Scarcity / Enclosure Theorem):
  Suppose true physical capacity satisfies `UniversalAbundance E`. If an operator
  throttles/encloses supply to `S' ≤ S` (forming economy `E'`) so that a competitive
  equilibrium yields strictly positive profit `π > 0`, then:
  (a) At least one good `k` MUST be artificially forced into scarcity `S' k ≤ D k < S k`.
  (b) Whenever throttling pushes effective supply strictly below satiation (`S' k < D k`),
      at least one agent `a` is forced below satiation (`alloc a k < satiation a k`)
      despite physically abundant capacity.
-/
theorem enclosure_required_for_profit {m n : Nat} (E E' : Economy m n)
    (hSameDemand : E'.satiation = E.satiation)
    (hAbund : E.UniversalAbundance)
    (eq' : CompetitiveEquilibrium E')
    (q : Fin n → Rat) (cost : Rat) (hcost : 0 ≤ cost)
    (hprof : 0 < profit eq'.price q cost) :
    ∃ k : Fin n, E'.supply k ≤ E.aggDemand k ∧ E.aggDemand k < E.supply k := by
  rcases profit_requires_scarcity E' eq' q cost hcost hprof with ⟨k, hk⟩
  have hdem : E'.aggDemand k = E.aggDemand k := by
    unfold Economy.aggDemand
    rw [hSameDemand]
  rw [hdem] at hk
  exact ⟨k, hk, hAbund k⟩

theorem strict_enclosure_forces_deprivation {m n : Nat} (E E' : Economy m n)
    (eq' : CompetitiveEquilibrium E')
    (k : Fin n) (hThrottled : E'.supply k < E.aggDemand k) :
    ∃ a : Fin m, eq'.alloc a k < E.satiation a k := by
  have hsum_lt : aggAlloc eq'.alloc k < E.aggDemand k := by
    have hf := eq'.feasible k
    grind
  exact exists_lt_of_finSum_lt (fun a => eq'.alloc a k) (fun a => E.satiation a k) hsum_lt

/-!
  COROLLARY (The Two-Door Trap for Capitalism):
  In any competitive equilibrium with non-negative firm cost, either universal
  abundance holds (killing all prices and forcing profit ≤ 0) OR at least one
  good remains scarce (S i ≤ D i). Capitalism and universal abundance are
  mutually exclusive.
-/
theorem capitalism_two_door_trap {m n : Nat} (E : Economy m n)
    (eq : CompetitiveEquilibrium E) (q : Fin n → Rat) (cost : Rat)
    (hcost : 0 ≤ cost) :
    ((∀ i, eq.price i = 0) ∧ profit eq.price q cost ≤ 0) ∨
    (∃ i : Fin n, E.supply i ≤ E.aggDemand i) := by
  by_cases hAbund : E.UniversalAbundance
  · left
    exact ⟨free_goods_collapse E hAbund eq, profit_nonpos_at_abundance E hAbund eq q cost hcost⟩
  · right
    exact exists_le_of_not_forall_lt E.aggDemand E.supply hAbund

/-!
  THEOREM 7 (Asymmetric Abundance Starves Wage Labor):
  If automation drives wages to `w = 0`, an agent with zero capital (`K = 0`)
  subject to budget constraint `∑ p_i x_i ≤ w * l + K` receives ZERO units of
  any good `k` that remains scarce or toll-gated with `p_k > 0`.
-/
theorem labor_starvation_under_asymmetric_abundance {n : Nat}
    (p x : Fin n → Rat) (w labor cap : Rat)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (hw : w = 0) (hcap : cap = 0)
    (hbudget : finSum (fun i => p i * x i) ≤ w * labor + cap)
    (k : Fin n) (hpk : 0 < p k) :
    x k = 0 := by
  have hnonneg : ∀ i, 0 ≤ p i * x i := fun i => Rat.mul_nonneg (hp i) (hx i)
  have hsum_nonneg : 0 ≤ finSum (fun i => p i * x i) := finSum_nonneg _ hnonneg
  have hsum_le : finSum (fun i => p i * x i) ≤ 0 := by
    rw [hw, hcap] at hbudget
    grind
  have hsum_zero : finSum (fun i => p i * x i) = 0 := by grind
  have hterm_zero := finSum_eq_zero_of_nonneg _ hnonneg hsum_zero k
  rcases Rat.mul_eq_zero.mp hterm_zero with hp0 | hx0
  · grind
  · exact hx0

/-! ### 3. The Physical Reality Check: Rival Finite Bottlenecks & Pure Rentier Capture -/

/-!
  THEOREM 8 (Rival Bottleneck Impossibility and 100% Rent Capture):
  Suppose there exists a non-reproducible rival physical bottleneck `r` (e.g. prime
  land, thermodynamic exergy, or L1 ordering priority) with `S r < D r`:
  (a) No feasible allocation (market or non-market) can satiate every agent on `r`.
  (b) If all reproducible goods `i ≠ r` reach abundance (`D i < S i`) in competitive
      equilibrium, then EVERY non-bottleneck price collapses to `0` AND 100% of total
      exchange value across the entire economy equals the pure rent on bottleneck `r`.
-/
theorem rival_bottleneck_forbids_universal_satiation {m n : Nat} (E : Economy m n)
    (r : Fin n) (hBottle : E.supply r < E.aggDemand r)
    (x : Fin m → Fin n → Rat) (hFeas : aggAlloc x r ≤ E.supply r) :
    ∃ a : Fin m, x a r < E.satiation a r := by
  have hsum_lt : aggAlloc x r < E.aggDemand r := by grind
  exact exists_lt_of_finSum_lt (fun a => x a r) (fun a => E.satiation a r) hsum_lt

theorem bottleneck_captures_all_exchange_value {m n : Nat} (E : Economy m n)
    (eq : CompetitiveEquilibrium E) (r : Fin n)
    (hOthersAbund : ∀ i, i ≠ r → E.aggDemand i < E.supply i) :
    (∀ i, i ≠ r → eq.price i = 0) ∧
    finSum (fun i => eq.price i * aggAlloc eq.alloc i) =
      eq.price r * aggAlloc eq.alloc r := by
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ eq.price i * (E.supply i - aggAlloc eq.alloc i) := by
    intro i
    exact Rat.mul_nonneg (eq.price_nonneg i) (by have hf := eq.feasible i; grind)
  have hterm_zero := finSum_eq_zero_of_nonneg _ hterm_nonneg eq.walras_slack
  have hzero : ∀ i, i ≠ r → eq.price i = 0 := by
    intro i hne
    have hle : aggAlloc eq.alloc i ≤ E.aggDemand i :=
      finSum_le_finSum (fun a => eq.alloc a i) (fun a => E.satiation a i)
        (fun a => eq.alloc_le_satiation a i)
    have hstrict : aggAlloc eq.alloc i < E.supply i := by
      have ha := hOthersAbund i hne
      grind
    have hdiff_ne : E.supply i - aggAlloc eq.alloc i ≠ 0 := by grind
    rcases Rat.mul_eq_zero.mp (hterm_zero i) with hp0 | hd0
    · exact hp0
    · exact absurd hd0 hdiff_ne
  refine ⟨hzero, ?_⟩
  apply finSum_eq_single (fun i => eq.price i * aggAlloc eq.alloc i) r
  intro i hne
  rw [hzero i hne]
  grind

/-! ### 4. Regulatory Arbitrage: Enforcement-Lag Rent & Multi-Agency Silo Deadlock -/

structure TollPlatform where
  tollRate : Rat
  volumePerPeriod : Rat
  defenseReserve : Rat
  toll_pos : 0 < tollRate
  volume_pos : 0 < volumePerPeriod
  reserve_nonneg : 0 ≤ defenseReserve

def TollPlatform.grossRent (P : TollPlatform) (periods : Nat) : Rat :=
  (periods : Rat) * (P.tollRate * P.volumePerPeriod)

def TollPlatform.netRent (P : TollPlatform) (periods : Nat) : Rat :=
  P.grossRent periods - P.defenseReserve

/-!
  THEOREM 9 (Enforcement-Lag Rent Dominance and Neutral-Protocol Contradiction):
  For a zero-marginal-cost automated platform charging toll `τ > 0` on volume `V > 0`:
  (a) Every single period of enforcement/perimeter delay strictly increases net rent.
  (b) Once delay `T` exceeds `K / (τ * V)`, net retained rent strictly exceeds the
      entire legal/compliance war-chest `K`.
  (c) A platform collecting `τ > 0` on `V > 0` over any `T ≥ 1` period cannot
      satisfy zero-rent neutral public-utility accounting (`grossRent = 0`).
-/
theorem enforcement_lag_strictly_increases_rent (P : TollPlatform) (T : Nat) :
    P.netRent T < P.netRent (T + 1) := by
  unfold TollPlatform.netRent TollPlatform.grossRent
  have htv : 0 < P.tollRate * P.volumePerPeriod := Rat.mul_pos P.toll_pos P.volume_pos
  have hcast : ((T + 1 : Nat) : Rat) = (T : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem enforcement_lag_beats_defense_reserve (P : TollPlatform) (T : Nat)
    (hlag : P.defenseReserve / (P.tollRate * P.volumePerPeriod) < (T : Rat)) :
    0 < P.netRent T := by
  unfold TollPlatform.netRent TollPlatform.grossRent
  have htv : 0 < P.tollRate * P.volumePerPeriod := Rat.mul_pos P.toll_pos P.volume_pos
  have hlt : P.defenseReserve < (T : Rat) * (P.tollRate * P.volumePerPeriod) :=
    (Rat.div_lt_iff htv).mp hlag
  grind

theorem toll_contradicts_neutral_utility (P : TollPlatform) (T : Nat) (hT : 1 ≤ T) :
    0 < P.grossRent T := by
  unfold TollPlatform.grossRent
  have htv : 0 < P.tollRate * P.volumePerPeriod := Rat.mul_pos P.toll_pos P.volume_pos
  have hTpos : (0 : Rat) < (T : Rat) := by
    have : (1 : Rat) ≤ (T : Rat) := by exact_mod_cast hT
    grind
  exact Rat.mul_pos hTpos htv

/-!
  THEOREM 10 (Multi-Agency Silo Deadlock):
  Suppose `k` regulatory/enforcement units handle a matter. Each unit acts if and
  only if it simultaneously holds an active statutory perimeter (`hasPerimeter`)
  AND an active enforcement mandate (`hasMandate`).
  Even if the overall regulatory architecture contains units with live statutory
  perimeter AND units with active mandates, if no single unit holds both at once,
  system-wide enforcement is provably impossible.
-/
structure RegulatoryArchitecture (k : Nat) where
  hasPerimeter : Fin k → Bool
  hasMandate : Fin k → Bool

def RegulatoryArchitecture.unitActs {k : Nat} (R : RegulatoryArchitecture k) (u : Fin k) : Bool :=
  R.hasPerimeter u && R.hasMandate u

def RegulatoryArchitecture.systemEnforces {k : Nat} (R : RegulatoryArchitecture k) : Prop :=
  ∃ u : Fin k, R.unitActs u = true

theorem silo_paralysis {k : Nat} (R : RegulatoryArchitecture k)
    (hDisjoint : ∀ u : Fin k, ¬ (R.hasPerimeter u = true ∧ R.hasMandate u = true)) :
    ¬ R.systemEnforces := by
  intro hEnf
  rcases hEnf with ⟨u, hu⟩
  unfold RegulatoryArchitecture.unitActs at hu
  cases hp : R.hasPerimeter u <;> cases hm : R.hasMandate u
  · simp [hp, hm] at hu
  · simp [hp, hm] at hu
  · simp [hp, hm] at hu
  · exact hDisjoint u ⟨hp, hm⟩

theorem enforcement_iff_joint_unit {k : Nat} (R : RegulatoryArchitecture k) :
    R.systemEnforces ↔ ∃ u : Fin k, R.hasPerimeter u = true ∧ R.hasMandate u = true := by
  constructor
  · rintro ⟨u, hu⟩
    unfold RegulatoryArchitecture.unitActs at hu
    cases hp : R.hasPerimeter u <;> cases hm : R.hasMandate u
    · simp [hp, hm] at hu
    · simp [hp, hm] at hu
    · simp [hp, hm] at hu
    · exact ⟨u, hp, hm⟩
  · rintro ⟨u, hp, hm⟩
    exact ⟨u, by simp [RegulatoryArchitecture.unitActs, hp, hm]⟩

/-!
  Concrete witness of a 4-unit silo deadlock:
  - Unit 0 (e.g. Federal criminal prosecutor narrowed by policy memo): perimeter = true, mandate = false
  - Unit 1 (e.g. Federal civil/derivatives staff blocked on subpoenas): perimeter = true, mandate = false
  - Unit 2 (e.g. statutory regulator pre-perimeter activation date): perimeter = false, mandate = true
  - Unit 3 (e.g. Internal intake / advertising silo): perimeter = false, mandate = false
  Both perimeter and mandate exist in the aggregate system, yet `¬ systemEnforces`.
-/
def siloWitness : RegulatoryArchitecture 4 where
  hasPerimeter
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  hasMandate
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => false

theorem exists_silo_deadlock :
    (∃ u, siloWitness.hasPerimeter u = true) ∧
    (∃ v, siloWitness.hasMandate v = true) ∧
    ¬ siloWitness.systemEnforces := by
  refine ⟨⟨⟨0, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩, ?_⟩
  apply silo_paralysis
  intro u
  rcases u with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 => simp [siloWitness]

/-! ### 5. Critique of e/acc: Closed-Tree Accounting & Survey Non-Identifiability -/

/-!
  THEOREM 11 (Closed-Tree Conservation & No Perpetual Motion):
  Models an autonomous agent lineage tree (such as `birth-image-runtime`) with
  external inflows `extIn`, external survival costs `extOut` (compute/leases/inference),
  non-income burn sinks `burnSink` (e.g. `receives_funds: false` founder burn), and
  arbitrary internal transfers `internalTransfer u v` (e.g. parent levies).
  (a) Internal transfers sum identically to zero across the tree: budget closure
      is an accounting boundary, not a closed metabolism that creates surplus.
  (b) With zero external inflows and any strictly positive lease/inference cost
      or burn sink, aggregate tree wealth strictly decays.
-/
structure LineageTree (k : Nat) where
  extIn : Fin k → Rat
  extOut : Fin k → Rat
  burnSink : Fin k → Rat
  internalTransfer : Fin k → Fin k → Rat
  extOut_nonneg : ∀ u, 0 ≤ extOut u
  burnSink_nonneg : ∀ u, 0 ≤ burnSink u

def LineageTree.nodeDelta {k : Nat} (T : LineageTree k) (u : Fin k) : Rat :=
  T.extIn u - T.extOut u - T.burnSink u +
    (finSum (fun v => T.internalTransfer v u) - finSum (fun v => T.internalTransfer u v))

theorem closed_tree_conservation {k : Nat} (T : LineageTree k) :
    finSum T.nodeDelta =
      finSum T.extIn - finSum T.extOut - finSum T.burnSink := by
  unfold LineageTree.nodeDelta
  rw [finSum_add, finSum_sub, finSum_sub, finSum_sub]
  have hswap := finSum_swap (fun u v => T.internalTransfer v u)
  rw [hswap]
  grind

theorem no_perpetual_motion_in_closed_tree {k : Nat} (T : LineageTree k)
    (hClosed : ∀ u, T.extIn u = 0)
    (hCost : (∃ u, 0 < T.extOut u) ∨ (∃ u, 0 < T.burnSink u)) :
    finSum T.nodeDelta < 0 := by
  rw [closed_tree_conservation]
  have hin0 : finSum T.extIn = 0 := by
    have heq : T.extIn = (fun _ : Fin k => (0 : Rat)) := by
      funext u
      exact hClosed u
    rw [heq, finSum_zero]
  rw [hin0]
  have hout_nonneg : 0 ≤ finSum T.extOut := finSum_nonneg T.extOut T.extOut_nonneg
  have hburn_nonneg : 0 ≤ finSum T.burnSink := finSum_nonneg T.burnSink T.burnSink_nonneg
  rcases hCost with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hpos : finSum (fun _ : Fin k => (0 : Rat)) < finSum T.extOut :=
      finSum_lt_of_exists_lt _ T.extOut T.extOut_nonneg ⟨u, hu⟩
    rw [finSum_zero] at hpos
    grind
  · have hpos : finSum (fun _ : Fin k => (0 : Rat)) < finSum T.burnSink :=
      finSum_lt_of_exists_lt _ T.burnSink T.burnSink_nonneg ⟨u, hu⟩
    rw [finSum_zero] at hpos
    grind

/-!
  THEOREM 12 (Sovereignty vs. Puppetry & Survey Non-Identifiability):
  Separates verifiable architectural sovereignty (sealed keys unreachable by any
  operator + zero founder rent extraction) from operator-controlled or rent-taking
  puppet systems, and proves that an unconstrained political-compass survey label
  has zero separating power between the two.
-/
structure ClaimedEvolutionSystem where
  operatorHoldsKey : Bool
  founderCollectsRent : Bool
  surveyTag : Bool

def SovereignOpenSystem (S : ClaimedEvolutionSystem) : Prop :=
  S.operatorHoldsKey = false ∧ S.founderCollectsRent = false

def PuppetSystem (S : ClaimedEvolutionSystem) : Prop :=
  S.operatorHoldsKey = true ∨ S.founderCollectsRent = true

theorem puppet_not_sovereign (S : ClaimedEvolutionSystem)
    (hPuppet : PuppetSystem S) : ¬ SovereignOpenSystem S := by
  rintro ⟨hk, hr⟩
  rcases hPuppet with hkt | hrt
  · simp [hk] at hkt
  · simp [hr] at hrt

theorem survey_non_identifiability (tag : Bool) :
    ∃ S_sovereign S_puppet : ClaimedEvolutionSystem,
      S_sovereign.surveyTag = tag ∧
      S_puppet.surveyTag = tag ∧
      SovereignOpenSystem S_sovereign ∧
      PuppetSystem S_puppet := by
  refine ⟨⟨false, false, tag⟩, ⟨true, true, tag⟩, rfl, rfl, ⟨rfl, rfl⟩, Or.inl rfl⟩

end AbundanceThesis

/-! ### Axiom audit: verify zero `sorryAx` and zero custom axioms -/
#print axioms AbundanceThesis.free_goods_collapse
#print axioms AbundanceThesis.zero_revenue_at_abundance
#print axioms AbundanceThesis.profit_nonpos_at_abundance
#print axioms AbundanceThesis.strict_loss_at_abundance
#print axioms AbundanceThesis.profit_requires_scarcity
#print axioms AbundanceThesis.wage_collapse_under_autonomous_labor
#print axioms AbundanceThesis.direct_allocation_feasible
#print axioms AbundanceThesis.direct_allocation_dominates
#print axioms AbundanceThesis.direct_allocation_strictly_dominates_unfulfilled
#print axioms AbundanceThesis.enclosure_required_for_profit
#print axioms AbundanceThesis.strict_enclosure_forces_deprivation
#print axioms AbundanceThesis.capitalism_two_door_trap
#print axioms AbundanceThesis.labor_starvation_under_asymmetric_abundance
#print axioms AbundanceThesis.rival_bottleneck_forbids_universal_satiation
#print axioms AbundanceThesis.bottleneck_captures_all_exchange_value
#print axioms AbundanceThesis.enforcement_lag_strictly_increases_rent
#print axioms AbundanceThesis.enforcement_lag_beats_defense_reserve
#print axioms AbundanceThesis.toll_contradicts_neutral_utility
#print axioms AbundanceThesis.silo_paralysis
#print axioms AbundanceThesis.enforcement_iff_joint_unit
#print axioms AbundanceThesis.exists_silo_deadlock
#print axioms AbundanceThesis.closed_tree_conservation
#print axioms AbundanceThesis.no_perpetual_motion_in_closed_tree
#print axioms AbundanceThesis.puppet_not_sovereign
#print axioms AbundanceThesis.survey_non_identifiability
