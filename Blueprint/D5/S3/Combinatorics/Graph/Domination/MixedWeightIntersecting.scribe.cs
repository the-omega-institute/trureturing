using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class MixedWeightIntersectingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting";
    private const string Prefix = Module + ".";
    private const string Digest = "An explicit minimum and attaining families for mixed multiplicative weights on maximal intersecting families.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/mehdinezhad2026comaximaldomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "unbounded-constructive-proof"),
        H("Mixed multiplicative weights on maximal intersecting families"),
        Blocks(
            Paragraph(Text("Mehdi-Nezhad's Problem 7.2 takes the ground set to be the first k positive integers, with k at least two. The type graph joins disjoint nonempty proper subsets. With positive cardinal weights each type has an independent fibre of that size, and adjacent types have completely joined fibres. Theorem 4.1 identifies independent dominating sets with unions of the fibres of maximal intersecting families. Section 4 defines the objective for arbitrary positive real weights directly as a finite-family minimum.")),
            Paragraph(Text("The problem takes positive real c and positive real factors t, with a factor strictly below one and a factor strictly above one. Theorem 4.4 handles all factors at most one by using nonnegative logarithms and a strictly increasing additive perturbation to select a cheaper member of each complementary pair. Proposition 6.5 handles all factors at least one by adding the full set, normalizing to biased product weights, and applying monotonicity and the uniform-bias intersection bound of Theorem 6.4. A star at a least factor attains that case.")),
            Describe.Lean(DescribeId.Create("mixed-weight-maximal-intersecting"),
                DeclarationHandle.Create(Prefix + "MaximalIntersecting"),
                H("Maximal intersecting families"),
                StatementSource.FromAuthor(Disp(MaximalFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The type family consists of the nonempty proper subsets. Intersecting means any two members meet, including equal members. Maximality is by inclusion within the type family. The Lean ground set is Fin k, relabelled by subtracting one from each original label."))),
                DescribeRole.Definition),
            Definition("independentDomination", "Weighted independent domination",
                Equal(Objective, Seq(Min, Underscore,
                    Grp(F.Id("F"), Sp, InMacro, Sp, Call("maximalFamilies", K)), Sp,
                    Call("familyWeight", C, T, F.Id("F")))),
                "The objective takes the finite minimum of the family weights. Each family weight sums the type weights, and each type weight is c times the product of its coordinate factors. The argument h witnesses that the finite family collection is nonempty."),
            Definition("mixedValue", "The candidate minimum",
                Equal(Value, MixedValueFormula()),
                "Write t with a set subscript for the product of the factors in that set and use one for the empty product. L comprises the factors strictly below one. Its complement H includes the neutral factors. The final subtraction removes the contribution of the full ground set."),
            Definition("minimizingFamily", "The low-coordinate threshold",
                Equal(Family, ThresholdFormula()),
                "Compare the product on the low coordinates of a type with the product on their complement within L. At equality, select the type containing the specified low coordinate ell."),
            Describe.Lean(DescribeId.Create("mixed-weight-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Exact minimum and attainment for every low tie breaker"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The theorem covers every natural k, every nonnegative real c, and positive real factors with at least one factor strictly below one. It applies to Problem 7.2 because a positive c is nonnegative and the printed mixed domain supplies a factor below one.")),
                    Paragraph(Text("The low coordinate ensures the ground set is nonempty. Maximality and intersection give one member of each complementary pair of proper types, as in Lemma 4.2 of the paper. Adding the full ground set gives a family on the Boolean cube that selects one member of every complementary pair and is closed under taking supersets.")),
                    Paragraph(Text("Normalize the product weights on the cube by the product of one plus each factor. Set the factors in H to one to form the base weights. Their products have equality in the lattice log-supermodularity condition. The indicator of the extended family and the product tilt restoring the H factors are increasing, so Mathlib's FKG inequality makes the normalized family weight at the base no larger than at the original factors.")),
                    Paragraph(Text("At the base, each pair contributes at least the cheaper product. Summing over all subsets counts each pair twice. Projection to L gives the same multiplicity for every low-coordinate subset, and the multiplicity cancels in the normalization. Multiplication by the nonnegative c preserves the inequality. Subtracting the weight of the full set gives the displayed lower bound.")),
                    Paragraph(Text("On L strict inclusion decreases the product and increases its complementary product. The threshold is therefore increasing and chooses exactly one element of each low-coordinate pair, even in a tie. Its extension to the cube depends only on L, so the sum over H contributes the full product of one plus each H factor. Restricting to proper types gives a maximal intersecting family and attains the bound for every low tie breaker."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mehdi-nezhad-2026-mixed-weight-independent-domination"),
                    ResolutionKind.Proved))), []));

    private static DocumentBlock Definition(string selector, string title, Formula formula, string explanation) =>
        Describe.Lean(DescribeId.Create("mixed-weight-" + selector.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + selector), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(explanation))), DescribeRole.Definition);

    private static Formula K => F.Id("k");
    private static Formula C => F.Id("c");
    private static Formula T => F.Id("t");
    private static Formula J => F.Id("j");
    private static Formula A => F.Id("A");
    private static Formula B => F.Id("B");
    private static Formula U => F.Id("U");
    private static Formula Low => F.Id("L");
    private static Formula High => F.Id("H");
    private static Formula Types => Call("properTypes", K);
    private static Formula Family => Call("minimizingFamily", T, F.Id("ell"));
    private static Formula Value => Call("mixedValue", C, T);
    private static Formula Objective => Call("independentDomination", C, T, F.Id("h"));

    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula SubsetOf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula ImpliesTo(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula ProductOn(Formula set) => new Formula.Subscript(T, set);
    private static Formula Difference(Formula a, Formula b) => Seq(a, Sp, Setminus, Sp, b);

    private static Formula MaximalFormula()
    {
        var family = F.Id("F");
        var extension = F.Id("E");
        var maximal = All("E", Call("powerset", Types), ImpliesTo(
            And(Call("Intersecting", extension), SubsetOf(family, extension)), Equal(extension, family)));
        return new Formula.Logic(Call("MaximalIntersecting", family), FormulaLogicOperator.Iff,
            And(SubsetOf(family, Types), And(Call("Intersecting", family), maximal)));
    }

    private static Formula MixedValueFormula()
    {
        var highFactor = Seq(Prod, Underscore, Grp(J, Sp, InMacro, Sp, High), Sp,
            Open, D(1), Sp, Plus, Sp, ProductOn(J), Close);
        var lowSum = Seq(Sum, Underscore, Grp(B, Sp, Subseteq, Sp, Low), Sp,
            Min, Open, ProductOn(B), Comma, Sp, ProductOn(Difference(Low, B)), Close);
        return Subtract(Multiply(Multiply(new Formula.Fraction(C, D(2)), highFactor), lowSum),
            Multiply(C, ProductOn(U)));
    }

    private static Formula ThresholdFormula()
    {
        var part = Call("inter", A, Low);
        var included = ProductOn(part);
        var excluded = ProductOn(Difference(Low, part));
        var selected = Or(Less(included, excluded), And(Equal(included, excluded), Member(F.Id("ell"), A)));
        return Seq(OpenBrace, A, Sp, InMacro, Sp, Types, Sp, Mid, Sp, selected, CloseBrace);
    }

    private static Formula ResultFormula()
    {
        var attaining = All("ell", Low, And(Call("MaximalIntersecting", Family),
            Equal(Call("familyWeight", C, T, Family), Value)));
        var conclusion = Some("h", Call("Nonempty", Call("maximalFamilies", K)),
            And(Equal(Objective, Value), attaining));
        var positive = All("j", U, Less(D(0), ProductOn(J)));
        var below = Some("j", U, Less(ProductOn(J), D(1)));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var factors = new Formula.TypeArrow(U, real);
        var nonnegative = new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual, C);
        var hypotheses = And(nonnegative, And(positive, below));
        return All("k", Seq(Mathbb, Grp(F.Id("N"))),
            All("c", real, All("t", factors, ImpliesTo(hypotheses, conclusion))));
    }
}
