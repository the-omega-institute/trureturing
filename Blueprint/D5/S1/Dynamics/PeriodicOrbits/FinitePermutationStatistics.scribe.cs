using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.PeriodicOrbits;

internal sealed class FinitePermutationStatisticsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed points of positive powers give least-period counts, and selections of whole cycles give invariant-subset counts.",
        H("Period counts and invariant subsets of finite permutations"),
        Blocks(
            Definition("periodCount", "Least-period count",
                "For a permutation σ of a Fintype α and a natural j, this is the Fintype cardinality of "
                + "OrbitCounting.Stratum for the underlying self-map and period j. In particular period zero has count zero."),
            Definition("periodVector", "Finite period vector",
                "For a permutation σ of a Fintype α and a natural m, this function from Fin m to ℕ assigns "
                + "periodCount σ (i.val + 1) to i."),
            Theorem("cycleLengthMultiplicity_eq_periodCount_div", "Period counts give cycle multiplicities",
                "For a permutation φ of a Fintype α and every natural j, FiniteSelfMapConjugacy.cycleLengthMultiplicity "
                + "of the underlying self-map at j equals periodCount φ j divided by j in ℕ."),
            Definition("periodInversion", "Signed divisor transform",
                "For B from ℕ to ℕ and j in ℕ, this integer sums μ(j / d) times the integer cast of B(d) over "
                + "j.divisors. The divisor finset is empty at j = 0."),
            Theorem("periodInversion_eq_periodCount", "Möbius inversion recovers the least-period count",
                "Let σ permute a Fintype α and let B from ℕ to ℕ satisfy B(d) = Nat.card of the subtype "
                + "of x in α with σᵈ(x) = x for every positive natural d. At every natural j, periodInversion B j "
                + "equals the integer cast of periodCount σ j. At positive j the divisor sum is OrbitCounting.delta "
                + "applied to fixedCount. The identities delta_fixed_count, multiplicity_eq_orbit_card and stratum_card "
                + "identify it with the stratum cardinality."),
            Theorem("periodInversion_spec", "Divisibility, support and total of the transform",
                "Let σ permute a Fintype α of cardinality N and let B from ℕ to ℕ give Nat.card of the fixed-point "
                + "subtype of σᵈ at every positive natural d. Then for every natural j, periodInversion B j is "
                + "nonnegative and divisible by the integer cast of j. It vanishes for j > N, and its sum over "
                + "the inclusive interval from 1 to N equals the integer cast of N."),
            Definition("PermCycle", "The type of cycles",
                "For a permutation φ of any type α, this is the quotient of α by Equiv.Perm.SameCycle.setoid φ. "
                + "A fixed point gives a singleton cycle."),
            Definition("cycleAt", "The cycle containing a point",
                "For a permutation φ of any type α, cycleAt maps a point x of α to its quotient class in PermCycle φ."),
            Definition("FixedSizedSubsets", "The subtype of invariant subsets of a given size",
                "For a permutation φ of any type α and a natural k, this is the subtype of Finset α consisting "
                + "of s with s.map φ.toEmbedding = s and s.card = k."),
            Definition("allCycles", "The finset of all cycles",
                "For a permutation φ of a Fintype α, the image of the universal finset under cycleAt φ gives a "
                + "Finset of PermCycle φ."),
            Definition("cyclePoints", "The points in a cycle",
                "For a permutation φ of a Fintype α and c in PermCycle φ, this Finset of α consists of the points "
                + "whose cycleAt φ equals c."),
            Definition("cycleLength", "Cycle length",
                "For a permutation φ of a Fintype α and c in PermCycle φ, the length is the natural cardinality "
                + "of cyclePoints φ c."),
            Definition("unionOfCycles", "The union of selected cycles",
                "For a permutation φ of a Fintype α and t in Finset (PermCycle φ), the union is the Finset of α "
                + "whose points have cycleAt φ in t."),
            Definition("fixedSubsetsEquiv", "Invariant subsets correspond to cycle selections",
                "For a permutation φ of a Fintype α, this equivalence takes the subtype of s in Finset α with "
                + "s.map φ.toEmbedding = s to Finset (PermCycle φ). It sends s to its image under cycleAt φ. "
                + "The inverse takes the union of the selected cycles."),
            Theorem("card_unionOfCycles", "The lengths of selected cycles add",
                "For a permutation φ of a Fintype α and any t in Finset (PermCycle φ), the cardinality of "
                + "unionOfCycles φ t equals the sum of cycleLength φ c over c in t."),
            Definition("cycleSelections", "Selections with prescribed total length",
                "For a permutation φ of a Fintype α and a natural k, this finset of finsets of PermCycle φ "
                + "filters the powerset of allCycles φ to the selections whose lengths sum to k."),
            Definition("fixedSizedSubsetsEquiv", "The equivalence at fixed size",
                "For a permutation φ of a Fintype α and a natural k, this equivalence takes FixedSizedSubsets φ k "
                + "to the subtype of selections belonging to cycleSelections φ k. The union cardinality identity "
                + "transports the size condition."),
            Theorem("cycleLength_cycleAt", "A cycle has the least period of its points",
                "For a permutation φ of a Fintype α and x in α, cycleLength φ (cycleAt φ x) equals the minimal "
                + "period of x under the underlying self-map. Iterating x through the phases of that period "
                + "enumerates the fiber of cycleAt over cycleAt φ x."),
            Theorem("card_cyclesOfLength", "The cardinality of a length fiber",
                "For a permutation φ of a Fintype α and a positive natural j, the cardinality of allCycles φ "
                + "filtered by cycleLength φ c = j equals cycleLengthMultiplicity of the underlying self-map at j."),
            Theorem("nat_card_fixedSizedSubsets_eq_coeff", "The invariant-subset coefficient",
                "For a permutation φ of a Fintype α of cardinality N and every natural k, Nat.card of "
                + "FixedSizedSubsets φ k is the degree-k coefficient in Polynomial ℕ of the product over "
                + "1 ≤ j ≤ N of (1 + Xʲ) raised to cycleLengthMultiplicity of the underlying self-map at j. "
                + "Each cycle contributes a choice of weight zero or its full length."),
            Theorem("coeff_cycleProduct_eq_partitionBinomial", "The coefficient as a sum over partitions",
                "Let C map ℕ to ℕ and vanish at every j > N, where N is natural. For every natural k, the "
                + "degree-k coefficient in Polynomial ℕ of the product over 1 ≤ j ≤ N of (1 + Xʲ) raised "
                + "to C(j) equals the sum over p in Nat.Partition k of the product over 1 ≤ j ≤ k "
                + "of C(j).choose (p.parts.count j). Mathlib's Nat.Partition.genFun_eq_tprod and "
                + "Nat.Partition.coeff_genFun give the reindexing, with weight one at each length absent from p."),
            Theorem("cycleLengthMultiplicity_eq_zero_of_card_lt", "Cycle counts vanish above the carrier size",
                "For a permutation φ of a Fintype α and a natural j strictly larger than Fintype.card α, "
                + "cycleLengthMultiplicity of the underlying self-map at j is zero."),
            Theorem("nat_card_fixedSizedSubsets_eq_partitionBinomial", "The invariant-subset binomial sum",
                "For a permutation φ of a Fintype α and every natural k, Nat.card of FixedSizedSubsets φ k "
                + "equals the sum over p in Nat.Partition k of the product over 1 ≤ j ≤ k of the binomial "
                + "coefficient choosing p.parts.count j cycles from cycleLengthMultiplicity of the underlying "
                + "self-map at j. This includes k = 0 and sizes larger than the carrier.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Descent/FiniteSelfMapConjugacy")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/PeriodicOrbits/OrbitCounting"))]));

    private static DocumentBlock.Describe Definition(string declaration, string title, string text) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Definition);

    private static DocumentBlock.Describe Theorem(string declaration, string title, string text) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Theorem);

    private static DocumentBlock.Describe DescribeDeclaration(
        string declaration, string title, string text, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            role);
}
