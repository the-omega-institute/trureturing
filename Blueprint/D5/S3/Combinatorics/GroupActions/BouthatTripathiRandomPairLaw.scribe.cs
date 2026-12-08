using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupActions;

internal sealed class BouthatTripathiRandomPairLawDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/bouthattripathi2025subsetorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact joint distribution of least-period counts and invariant-subset counts for a uniform ordered pair of permutations.",
        H("Bouthat–Tripathi Problem 1"),
        Blocks(
            Paragraph(Text("Problem 1 (§5, p. 16) asks for the joint law of the numbers of elements of each least positive period and, in particular, for the law of the number of fixed k-element subsets. The source is Number of orbits of k-subsets of permutations by Ludovick Bouthat and Raghavendra Tripathi (2025), arXiv:2508.07463v1.")),
            Paragraph(Text("For every natural n, including zero, let Sₙ be the symmetric group on Fin n and put N = n!. Draw an ordered pair g = (g₁, g₂) uniformly from the N² actual pairs in Sₙ². Its translation is x ↦ g₁ x g₂ on Sₙ. Write L(g,j) for the number of elements of least positive period j, with L(g,0) = 0, and Fₖ(g) for the number of k-element subsets of Sₙ sent to themselves as sets by this translation. The outcome (A,F) has A = (L(g,j)) for 1 ≤ j ≤ N and F = (Fₖ(g)) for 0 ≤ k ≤ N.")),
            Paragraph(Text("Write Pₙ = Part(n)² for the ordered pairs of full partitions of n, including one-cycles and the empty partition at n = 0. Let p(g) record the two full cycle partitions of g in sample order. The centralizer order z(q) for a partition q is the product of ℓᵐ m! over its distinct part lengths ℓ of multiplicity m. The fiber of p has size (N/z(p₁))(N/z(p₂)), so its rational mass is w(p) = 1/(z(p₁)z(p₂)).")),
            Paragraph(Text("For d > 0, form each powered partition by replacing a part ℓ by gcd(ℓ,d) parts of length ℓ/gcd(ℓ,d). The fixed-point table Bₚ(d) is the centralizer order of the common powered partition if the two powered partitions agree, and zero otherwise. A fixed element of the d-th iterate conjugates the inverse of g₂ᵈ to g₁ᵈ. When there is a solution, the solutions form a left coset of the centralizer of g₂ᵈ.")),
            Paragraph(Text("For j > 0 the signed Möbius transform Hₚ(j) sums μ(j/d) Bₚ(d) over the positive divisors d of j, and Hₚ(0) = 0. For every actual pair g and every natural j, H at p(g) equals L(g,j) as an integer. Write Hₚ⁺(j) for the conversion of Hₚ(j) to a natural number, which takes the maximum with zero. For j > 0 the number of j-cycles is Cₚ(j) = Hₚ⁺(j)/j in natural arithmetic, and Cₚ(j) = 0 for j > N. Let h(p) have entries Hₚ⁺(j) for 1 ≤ j ≤ N. An invariant subset chooses whole cycles, so for every natural k the predicted count fₖ(p) is the coefficient of uᵏ in the product over 1 ≤ j ≤ N of (1 + uʲ) raised to Cₚ(j). Write f(p) for the vector of these coefficients at 0 ≤ k ≤ N and J(p) = (h(p), f(p)).")),
            Definition("translation", "Two-sided translation",
                "For any group G and elements a and b of G, T(a,b) is the permutation of G given by left "
                + "multiplication by a followed by right multiplication by b. The display holds for every x in G.",
                Equal(Apply(Translation(F.Id("a"), F.Id("b")), F.Id("x")),
                    F.Seq(F.Id("a"), F.Thin, F.Id("x"), F.Thin, F.Id("b")))),
            Theorem("translation_pow", "Powers of a two-sided translation",
                "For any group G, elements a and b of G, and natural d, this is an equality of permutations of G.",
                Equal(new Formula.Power(Translation(F.Id("a"), F.Id("b")), F.Id("d")),
                    Translation(new Formula.Power(F.Id("a"), F.Id("d")),
                        new Formula.Power(F.Id("b"), F.Id("d"))))),
            Theorem("fixedPoints_translation_eq_leftCoset", "Fixed points form a left coset",
                "Let a, b, and x₀ be elements of a group G with T(a,b)(x₀) = x₀. The set of all x in G "
                + "with T(a,b)(x) = x equals the left coset obtained by multiplying the centralizer of b "
                + "on the left by x₀."),
            Theorem("nat_card_fixedPoints_translation", "Natural cardinality of the fixed points",
                "For any group G and elements a and b, Nat.card of the subtype of x in G with T(a,b)(x) = x "
                + "equals Nat.card of the subgroup centralizing b if b⁻¹ is conjugate to a, and equals zero "
                + "otherwise. Nat.card assigns zero to an infinite type."),
            Definition("PermutationPair", "Ordered permutation pairs",
                "For any natural n, this is the product of Equiv.Perm (Fin n) with itself, with the two "
                + "permutations in sample order."),
            Definition("PartitionPair", "Ordered partition pairs",
                "For any natural n, this is the product of Nat.Partition n with itself."),
            Definition("partitionsOfPair", "Full cycle partitions of a pair",
                "For any ordered pair g of permutations of Fin n, p(g) applies finPartition to its two "
                + "components in order. Each component of the output is a partition of n including one-cycles."),
            Definition("uniformPairMass", "Uniform mass of a pair event",
                "For any predicate on ordered pairs of permutations of Fin n, count the pairs in the universal "
                + "finset satisfying the predicate and divide the count by (n!)² in ℚ."),
            Definition("partitionWeight", "Weight of a full partition",
                "For any partition q of n, its weight is 1 divided by centralizerFactor q after casting the "
                + "factor to ℚ."),
            Definition("partitionPairWeight", "Weight of an ordered partition pair",
                "For any ordered pair p of partitions of n, w(p) is the rational product of the two "
                + "partition weights."),
            Theorem("uniformPairMass_eq_partitionSum", "Group an event by its partition pairs",
                "Let an event on ordered permutation pairs on Fin n and a predicate on ordered pairs of "
                + "partitions of n satisfy the following condition for every g. The event holds at g if and "
                + "only if the predicate holds at p(g). The uniform mass of the event then equals the sum "
                + "of w(p) over partition pairs p satisfying the predicate."),
            Theorem("uniformPairOutcome_eq_partitionSum", "Events of a partition-determined outcome",
                "Let an outcome map on ordered permutation pairs on Fin n and another map on ordered pairs "
                + "of partitions of n take values in the same arbitrary type. Suppose that for each g the "
                + "first outcome at g equals the second at p(g). For every predicate on the outcome type, "
                + "the uniform mass of the pairs where the first outcome satisfies the predicate equals the sum "
                + "of w(p) over partition pairs p where the second outcome satisfies it."),
            Theorem("sum_partitionPairWeight", "Total partition-pair weight",
                "For every natural n, the sum ranges over all ordered pairs of partitions of n and is taken in ℚ.",
                Equal(F.Seq(new Formula.Subscript(F.Sum, PartitionIndex()), F.Thin, Weight()), F.D(1))),
            Definition("partitionFixedCount", "Fixed-point table from two partition families",
                "Given two functions from ℕ to Nat.Partition n and any natural d, compare their values at d. "
                + "If these agree, return the natural centralizerFactor of the common partition. Otherwise "
                + "return zero."),
            Definition("JointOutcome", "Type of the two observed vectors",
                "For any natural n and N = n!, this is the product of the function types from Fin N to ℕ and "
                + "from Fin (N + 1) to ℕ, in that order."),
            Definition("jointStatistics", "Observed joint statistics",
                "For an ordered pair g of permutations of Fin n, take the translation T(g₁,g₂) on Sₙ. With "
                + "N = n!, the first vector at i in Fin N is the number of elements of least positive period "
                + "i.val + 1. The second vector at k in Fin (N + 1) is Nat.card of the subtype of "
                + "k.val-element subsets of Sₙ that this translation sends to themselves."),
            Definition("partitionJointStatistics", "Joint statistics from a supplied power operation",
                "Given a map Q taking a partition of n and a natural exponent to a partition of n, and an ordered "
                + "partition pair p, form the table partitionFixedCount from the two functions Q(p₁,·) and Q(p₂,·). "
                + "Let H be the signed Möbius transform periodInversion of that table and N = n!. The first "
                + "vector at i in Fin N is H(i.val + 1).toNat. The second at k in Fin (N + 1) is the "
                + "coefficient of degree k.val in the product in Polynomial ℕ of (1 + Xʲ) raised to "
                + "H(j).toNat / j over 1 ≤ j ≤ N. Division is natural division."),
            Theorem("jointStatistics_eq_partitionJointStatistics", "The supplied power operation recovers both vectors",
                "Let Q map a partition of n and a natural exponent to a partition of n. Suppose that "
                + "Q(finPartition σ,d) = finPartition (σᵈ) for every permutation σ of Fin n and every positive "
                + "natural d. For every ordered permutation pair g on Fin n, jointStatistics g equals "
                + "partitionJointStatistics Q (p(g)) as a pair of vectors."),
            Theorem("uniformPairMass_joint_of_powerPartition", "Joint law from a supplied power operation",
                "Let Q map a partition of n and a natural exponent to a partition of n and satisfy "
                + "Q(finPartition σ,d) = finPartition (σᵈ) for every permutation σ of Fin n and every positive "
                + "natural d. For every predicate E on JointOutcome n, the uniform mass of permutation pairs g "
                + "with E(jointStatistics g) equals the sum of w(p) over ordered partition pairs p with "
                + "E(partitionJointStatistics Q p)."),
            Definition("gcdFixedCount", "The gcd-powered fixed-point table",
                "For each ordered partition pair p and every natural d, apply gcdPowerPartition at d to "
                + "both components. Bₚ(d) is the natural centralizerFactor of the common powered partition "
                + "when the partitions agree, and zero otherwise."),
            Definition("gcdPeriodInversion", "Signed inversion of the gcd-powered table",
                "For each ordered partition pair p, Hₚ is the integer-valued periodInversion of Bₚ. For positive "
                + "j, it sums μ(j/d) times the integer cast of Bₚ(d) over the positive divisors d of j. "
                + "At j = 0 the divisor sum is empty and Hₚ(0) = 0."),
            Definition("gcdCycleCount", "Cycle count from the signed table",
                "For each ordered partition pair p and every natural j, Cₚ(j) is Hₚ(j).toNat divided by j "
                + "in ℕ, using the same expression at j = 0."),
            Definition("gcdPeriodVector", "The period vector from the signed table",
                "For each ordered partition pair p, the vector h(p) at i in Fin (n!) is Hₚ(i.val + 1).toNat."),
            Definition("gcdFixedSubsetCount", "The invariant-subset coefficient",
                "For each ordered partition pair p and every natural k, fₖ(p) is the degree-k coefficient "
                + "of the product in Polynomial ℕ of (1 + Xʲ) raised to Cₚ(j) over 1 ≤ j ≤ n!."),
            Definition("gcdJointStatistics", "Joint statistics for a partition pair",
                "For each ordered partition pair p, J(p) has first component h(p) on Fin (n!). The second "
                + "component sends k in Fin (n! + 1) to gcdFixedSubsetCount p k.val."),
            Theorem("gcdPeriodInversion_eq_periodCount", "The signed table gives the actual least-period count",
                "For every ordered pair g of permutations of Fin n and every natural j, including zero, "
                + "the entry of the signed table for p(g) at j equals the integer cast of L(g,j)."),
            Theorem("gcdPeriodInversion_spec", "Nonnegativity, divisibility, cutoff, and total",
                "Let p be any ordered pair of partitions of n and N = n!. For every natural j, including zero, "
                + "Hₚ(j) is nonnegative and divisible in ℤ by the integer cast of j. For every natural j > N, "
                + "Hₚ(j) = 0. The sum of Hₚ(j) over 1 ≤ j ≤ N equals the integer cast of N."),
            Theorem("uniformPairMass_gcdJoint", "The joint law from the gcd-powered table",
                "For every predicate E on JointOutcome n, the uniform mass of pairs g with E(jointStatistics g) "
                + "equals the sum of w(p) over partition pairs p with E(J(p)).", JointLaw()),
            Describe.Lean(
                DescribeId.Create("bouthat-tripathi-random-pair-law"),
                DeclarationHandle.Create("D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result"),
                H("Joint law, marginals, and exact counts"),
                StatementSource.FromAuthor(F.Disp(JointLaw())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The joint law in the display holds for every predicate E on ordered pairs of vectors of the same shapes as A and F, with natural entries. For every period vector a indexed by 1 ≤ j ≤ N and every subset-count vector t indexed by 0 ≤ k ≤ N, with arbitrary natural entries, the joint point mass is")),
                    new DocumentBlock.DisplayFormula(JointPointMass()),
                    Paragraph(Text("For every such period vector a, the period-vector marginal is")),
                    new DocumentBlock.DisplayFormula(VectorMarginal("A", "h", "a")),
                    Paragraph(Text("For every natural m and every pair of maps ℓ, a from Fin m to the naturals, the period-window marginal is given by the display. The query ℓ can repeat lengths and can include zero and lengths above N. The case m = 0 is included.")),
                    new DocumentBlock.DisplayFormula(PeriodWindow()),
                    Paragraph(Text("For every natural-valued vector t indexed by 0 ≤ k ≤ N, the subset-vector marginal is")),
                    new DocumentBlock.DisplayFormula(VectorMarginal("F", "f", "t")),
                    Paragraph(Text("For every natural k with k ≤ N and every natural t, the fixed-k marginal is")),
                    new DocumentBlock.DisplayFormula(FixedSizeMarginal()),
                    Paragraph(Text("For every actual ordered pair g and every natural j > N, the actual period count L(g,j) is zero.")),
                    Paragraph(Text("For every partition pair p in Pₙ and every natural k, including k > N, the coefficient fₖ(p) equals the following partition-binomial sum. Here mⱼ(ρ) is the multiplicity of j in ρ, and binom counts choices of distinct cycles.")),
                    new DocumentBlock.DisplayFormula(Equal(AtSize("f", F.Id("p")), PartitionBinomial(F.Id("p")))),
                    Paragraph(Text("For every actual ordered pair g and every natural k, including k > N, the actual fixed-subset count uses the cycle counts of p(g) in the same sum.")),
                    new DocumentBlock.DisplayFormula(Equal(AtSize("F", F.Id("g")), PartitionBinomial(Call("p", F.Id("g"))))),
                    Paragraph(Text("For every partition pair p in Pₙ the endpoint coefficients at k = 0 and k = N both equal one, corresponding to choosing the empty subset and the entire set.")),
                    Paragraph(Text("The weights sum to one over all ordered partition pairs. The actual joint point masses sum to one over the image J(Pₙ), where each distinct outcome is counted once.")),
                    new DocumentBlock.DisplayFormula(Normalizations()),
                    Paragraph(Text("Theorem 2.1 of the cited paper gives the pointwise binomial count. Corollary 2.3 gives the pointwise period formula and averages the fixed-subset count to obtain the orbit count. The joint law here groups the class weights by the full finite outcome."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bouthat-tripathi-random-pair-statistics"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock.Describe Definition(string declaration, string title, string text, Formula? formula = null) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Definition, formula);

    private static DocumentBlock.Describe Theorem(string declaration, string title, string text, Formula? formula = null) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Theorem, formula);

    private static DocumentBlock.Describe DescribeDeclaration(
        string declaration, string title, string text, DescribeRole role, Formula? formula) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(F.Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            role);

    private static Formula Translation(Formula left, Formula right) => Call("T", left, right);

    private static Formula JointLaw()
    {
        var eventName = F.Id("E");
        return Equal(Probability(Apply(eventName, F.Id("A"), F.Id("F"))),
            PartitionSum(Apply(eventName, Call("h", F.Id("p")), Call("f", F.Id("p"))), Weight()));
    }

    private static Formula JointPointMass()
    {
        var p = F.Id("p");
        var a = F.Id("a");
        var t = F.Id("t");
        var condition = new Formula.Logic(Equal(Call("h", p), a), FormulaLogicOperator.And, Equal(Call("f", p), t));
        var denominator = F.Seq(Call("z", new Formula.Subscript(p, F.D(1))), F.Thin,
            Call("z", new Formula.Subscript(p, F.D(2))));
        return Equal(Probability(Equal(Tuple(F.Id("A"), F.Id("F")), Tuple(a, t))),
            PartitionSum(condition, new Formula.Fraction(F.D(1), denominator)));
    }

    private static Formula VectorMarginal(string actual, string predicted, string target) =>
        Equal(Probability(Equal(F.Id(actual), F.Id(target))),
            PartitionSum(Equal(Call(predicted, F.Id("p")), F.Id(target)), Weight()));

    private static Formula PeriodWindow()
    {
        var i = F.Id("i");
        var length = Apply(F.Ell, i);
        var actual = Call("L", F.Id("g"), length);
        var predictedCount = F.Seq(new Formula.Subscript(F.Id("H"), F.Id("p")), F.Caret, F.Grp(F.Plus));
        var predicted = Apply(predictedCount, length);
        var index = F.Seq(i, F.Sp, F.InMacro, F.Sp, Call("Fin", F.Id("m")));
        var target = F.Id("a");
        return Equal(Probability(Equal(new Formula.Subscript(Tuple(actual), index), target)),
            PartitionSum(Equal(new Formula.Subscript(Tuple(predicted), index), target), Weight()));
    }

    private static Formula FixedSizeMarginal() =>
        Equal(Probability(Equal(AtSize("F", F.Id("g")), F.Id("t"))),
            PartitionSum(Equal(AtSize("f", F.Id("p")), F.Id("t")), Weight()));

    private static Formula PartitionBinomial(Formula pair)
    {
        var j = F.Id("j");
        var partitions = F.Seq(F.Rho, F.Sp, F.InMacro, F.Sp,
            Apply(F.Seq(F.Operatorname, F.Grp(F.Id("Part"))), F.Id("k")));
        var lengths = F.Seq(F.D(1), F.Sp, F.Le, F.Sp, j, F.Sp, F.Le, F.Sp, F.Id("k"));
        var cycleCount = Apply(new Formula.Subscript(F.Id("C"), pair), j);
        var multiplicity = Apply(new Formula.Subscript(F.Id("m"), j), F.Rho);
        var choose = Apply(F.Seq(F.Operatorname, F.Grp(F.Id("binom"))), cycleCount, multiplicity);
        return F.Seq(new Formula.Subscript(F.Sum, partitions), F.Thin,
            new Formula.Subscript(F.Prod, lengths), F.Thin, choose);
    }

    private static Formula Normalizations()
    {
        var y = F.Id("y");
        var image = F.Seq(y, F.Sp, F.InMacro, F.Sp, Call("J", PartitionPairs()));
        var jointMass = Probability(Equal(Tuple(F.Id("A"), F.Id("F")), y));
        return F.Seq(Equal(F.Seq(new Formula.Subscript(F.Sum, PartitionIndex()), F.Thin, Weight()), F.D(1)),
            F.Comma, F.Quad,
            Equal(F.Seq(new Formula.Subscript(F.Sum, image), F.Thin, jointMass), F.D(1)));
    }

    private static Formula PartitionPairs() => new Formula.Subscript(F.Id("P"), F.Id("n"));
    private static Formula PartitionIndex() => F.Seq(F.Id("p"), F.Sp, F.InMacro, F.Sp, PartitionPairs());
    private static Formula Weight() => Call("w", F.Id("p"));
    private static Formula PartitionSum(Formula condition, Formula summand) =>
        F.Seq(new Formula.Subscript(F.Sum, F.Seq(PartitionIndex(), F.Sp, F.Mid, F.Sp, condition)), F.Thin, summand);
    private static Formula AtSize(string name, Formula argument) =>
        Apply(new Formula.Subscript(F.Id(name), F.Id("k")), argument);
    private static Formula Probability(Formula eventFormula) =>
        Apply(F.Seq(F.Mathbb, F.Grp(F.Id("P"))), eventFormula);
    private static Formula Tuple(params Formula[] entries) => Apply(F.Grp(), entries);

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
