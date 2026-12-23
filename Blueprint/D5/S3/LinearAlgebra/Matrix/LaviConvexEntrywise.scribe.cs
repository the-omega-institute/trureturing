using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class LaviConvexEntrywiseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise";
    private const string Digest = "Uniform blocks maximize convex entrywise objectives under a rank cap.";
    private static readonly LibraryNoteRef Lavi =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/lavi2026vectorpacking");

    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Type = Seq(Operatorname, Grp(F.Id("Type")), Star);
    private static readonly Formula UnitInterval = Seq(OpenBracket, D(0), Comma, D(1), CloseBracket);
    private static readonly Formula RealFunction = new Formula.TypeArrow(Reals, Reals);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "external-open-problem-resolution"),
        H("Convex entrywise objectives of doubly stochastic matrices"),
        Blocks(
            Paragraph(Text("Section 6.4 compares the cubic sums of the balanced two-by-two blocks and the blocks of "
                + "sizes one and three. The unbalanced partition gives the larger sum. The general optimization "
                + "can be reduced to finite labelings by combining row support reduction with a convex perspective.")),
            Definition("lavi-fiber-size", "fiberSize", "Fiber size", FiberSizeFormula(),
                "The cardinality counts all indices assigned to the given label. The index type is finite "
                + "and equality on the label type is decidable."),
            Definition("lavi-block-matrix", "blockMatrix", "Matrix associated with a labeling", BlockMatrixFormula(),
                "This is a real square matrix on the index type. Within each occupied fiber its entries equal "
                + "the reciprocal of the fiber size. All other entries are zero. Each occupied fiber gives "
                + "unit row and column sums, and the matrix factors through the label type when that type is finite."),
            Definition("lavi-fiber-objective", "fiberObjective", "Entrywise objective from fiber sizes",
                FiberObjectiveFormula(),
                "The baseline counts f(0) for each of the n² entries. An occupied fiber of size s replaces "
                + "that baseline on a square of s² entries with the value at the reciprocal of s. "
                + "An empty fiber contributes zero using the real inverse convention at zero."),
            Theorem("lavi-convex-entrywise-maximizer", "exists_convex_entrywise_maximizer",
                "A block maximizer for a convex entrywise objective", MaximizerFormula(),
                Blocks(
                    Paragraph(Text("Start with all row weights equal to one and sum the centered values of f "
                        + "in each row, subtracting f(0) for every entry. If the positive support exceeds the matrix rank, "
                        + "its rows are linearly dependent. Unit row sums force the dependence coefficients to sum "
                        + "to zero, so a nonzero dependence has both signs. Orient it to give a nonnegative change "
                        + "in the weighted score, then move along it until a weight reaches zero. Each move "
                        + "preserves the weighted column sums. Repetition leaves at most rank(A) positive weights.")),
                    Paragraph(Text("Scale the surviving rows by those weights. Every column still sums to one. "
                        + "For a nonnegative row of mass m, its centered perspective is m times the sum of "
                        + "f at the entries divided by m, each centered by subtracting f(0). The zero row contributes "
                        + "zero. The perspective is convex because mixing two rows mixes their normalized entries "
                        + "with weights proportional to the two scaled masses. Its sum over the surviving rows "
                        + "equals the weighted score.")),
                    Paragraph(Text("The scaled matrix belongs to a product of column simplexes. It is a convex "
                        + "combination of matrices with one unit entry per column. Convexity gives one such assignment "
                        + "whose summed perspective is at least that of the scaled matrix. A row assigned s columns "
                        + "has mass s and s normalized entries equal to 1/s when s is positive. Its perspective "
                        + "equals the centered contribution of the corresponding square block, with zero contribution "
                        + "for an empty row.")),
                    Paragraph(Text("Inject the surviving row indices into Fin r and label each original index by "
                        + "its assigned row. Restoring the baseline yields a block objective at least as large as "
                        + "the original objective. The labeling set is finite and nonempty for r at least one, "
                        + "so a maximum among these labelings gives a single feasible maximizer for all matrices."))),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lavi-2026-convex-entrywise-optimization"),
                    ResolutionKind.Proved,
                    additionalMembers: [
                        DeclarationHandle.Create(Module + ".power_sum_le"),
                        DeclarationHandle.Create(Module + ".exists_power_sum_eq")
                    ])),
            Theorem("lavi-power-sum-bound", "power_sum_le", "Upper bound for real entrywise powers",
                PowerBoundFormula(),
                Blocks(Paragraph(Text("For the real power p at least two, each occupied fiber of size s contributes "
                    + "s raised to 2−p. For two positive sizes a and b, replacing them by one and a+b−1 "
                    + "weakly increases their combined contribution. Iterating concentrates the excess above one "
                    + "in a single fiber. If the number of occupied fibers is below r, replacing that count by r "
                    + "weakly increases the resulting bound because the exponent 2−p is nonpositive.")))),
            Theorem("lavi-power-sum-attainment", "exists_power_sum_eq", "The exact power sum of the block matrix",
                PowerAttainmentFormula(),
                Blocks(Paragraph(Text("Choose one fiber with the natural-number size n−r+1 and give every other label "
                    + "a singleton fiber. This uses exactly n indices when 1 ≤ r ≤ n. For p ≠ 0, the off-block entries "
                    + "contribute zero, each singleton contributes one, and the large block contributes its size "
                    + "raised to 2−p.")),
                    Paragraph(Text("For p = 0, every real entry contributes one, including zero entries, so the sum "
                        + "is n². The stated expression also equals n² when r = 1. When r > 1 the expression counts "
                        + "the entries within the blocks, and at least one entry lies off the blocks, so it is "
                        + "strictly smaller than the sum. For p ≥ 2, the upper bound above makes the block sum a "
                        + "global maximum.")))))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        BlockSequence prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Lavi), prose,
            DescribeRole.Theorem, openProblemResolutionClaim: resolution);

    private static Formula FiberSizeFormula()
    {
        var c = F.Id("c");
        var b = F.Id("b");
        var i = F.Id("i");
        var fiber = Seq(Left, OpenBrace, i, Sp, InMacro, Sp, Iota, Sp, Mid, Sp,
            Equal(Apply(c, i), b), Right, CloseBrace);

        return Quantify(Forall, Seq(IndexTypes(), Sp, Typed(c, new Formula.TypeArrow(Iota, Kappa)),
            Sp, Typed(b, Kappa)), Equal(FiberSize(c, b), Call("card", fiber)));
    }

    private static Formula BlockMatrixFormula()
    {
        var c = F.Id("c");
        var i = F.Id("i");
        var j = F.Id("j");
        var sameLabel = Equal(Apply(c, j), Apply(c, i));
        var otherLabel = NotEqual(Apply(c, j), Apply(c, i));
        var entries = Seq(Begin, Grp(F.Id("cases")),
            Inverse(RealCast(FiberSize(c, Apply(c, i)))), Amp, Sp, sameLabel, RowBreak,
            D(0), Amp, Sp, otherLabel, End, Grp(F.Id("cases")));

        return Quantify(Forall, Seq(IndexTypes(), Sp, Typed(c, new Formula.TypeArrow(Iota, Kappa)),
            Sp, Typed(i, Iota), Sp, Typed(j, Iota)), Equal(Apply(BlockMatrix(c), i, j), entries));
    }

    private static Formula FiberObjectiveFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var f = F.Id("f");
        var c = F.Id("c");
        var b = F.Id("b");
        var size = RealCast(FiberSize(c, b));
        var baseline = Multiply(Power(RealCast(n), D(2)), Apply(f, D(0)));
        var contribution = Multiply(Power(size, D(2)), Round(Subtract(Apply(f, Inverse(size)), Apply(f, D(0)))));

        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Dimensions(n, r), Sp, Typed(f, RealFunction), Sp,
                Typed(c, Labeling(n, r)), Comma),
            Seq(Amp, Quad, Equal(Objective(f, c), Add(baseline, SumOver(b, Fin(r), contribution)))),
        ]);
    }

    private static Formula MaximizerFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var f = F.Id("f");
        var c = F.Id("c");
        var d = F.Id("d");
        var matrix = F.Id("A");
        var block = BlockMatrix(c);
        var objective = Objective(f, c);
        var labeling = Labeling(n, r);
        var dominatesLabels = Quantify(Forall, Typed(d, labeling), AtMost(Objective(f, d), objective));
        var dominatesMatrices = Quantify(Forall, Typed(matrix, MatrixType(n)),
            Seq(Stochastic(matrix, n), Sp, Implies, Sp, BoundedRank(matrix, r), Sp, Implies, Sp,
                AtMost(EntrySum(n, matrix, entry => Apply(f, entry)), objective)));

        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Dimensions(n, r), Comma, Sp, AtMost(D(1), r), Sp, Implies, Sp,
                Quantify(Forall, Typed(f, RealFunction), Call("ConvexOn", Reals, UnitInterval, f)), Sp, Implies),
            Seq(Amp, Quad, Exists, Sp, Typed(c, labeling), Comma, Sp, Open, Round(dominatesLabels)),
            Seq(Amp, Quad, Land, Sp, Stochastic(block, n)),
            Seq(Amp, Quad, Land, Sp, BoundedRank(block, r)),
            Seq(Amp, Quad, Land, Sp, Equal(EntrySum(n, block, entry => Apply(f, entry)), objective)),
            Seq(Amp, Quad, Land, Sp, Round(dominatesMatrices), Close),
        ]);
    }

    private static Formula PowerBoundFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var p = F.Id("p");
        var matrix = F.Id("A");

        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Dimensions(n, r), Sp, Typed(p, Reals), Comma, Sp,
                AtMost(r, n), Sp, Implies, Sp, AtMost(D(2), p), Sp, Implies),
            Seq(Amp, Quad, Forall, Sp, Typed(matrix, MatrixType(n)), Comma, Sp,
                Stochastic(matrix, n), Sp, Implies, Sp, BoundedRank(matrix, r), Sp, Implies),
            Seq(Amp, Quad, AtMost(EntrySum(n, matrix, entry => Power(entry, p)), PowerBound(n, r, p))),
        ]);
    }

    private static Formula PowerAttainmentFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var p = F.Id("p");
        var c = F.Id("c");
        var large = Ell;
        var b = F.Id("b");
        var block = BlockMatrix(c);
        var exponentCondition = Round(Seq(NotEqual(p, D(0)), Sp, Lor, Sp, Equal(r, D(1))));
        var singletons = Quantify(Forall, Typed(b, Fin(r)),
            Seq(NotEqual(b, large), Sp, Implies, Sp, Equal(FiberSize(c, b), D(1))));

        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, Dimensions(n, r), Sp, Typed(p, Reals), Comma, Sp,
                AtMost(D(1), r), Sp, Implies, Sp, AtMost(r, n), Sp, Implies, Sp, exponentCondition, Sp, Implies),
            Seq(Amp, Quad, Exists, Sp, Typed(c, Labeling(n, r)), Sp, Typed(large, Fin(r)), Comma, Sp,
                Open, Equal(FiberSize(c, large), Add(Subtract(n, r), D(1)))),
            Seq(Amp, Quad, Land, Sp, Round(singletons)),
            Seq(Amp, Quad, Land, Sp, Stochastic(block, n)),
            Seq(Amp, Quad, Land, Sp, BoundedRank(block, r)),
            Seq(Amp, Quad, Land, Sp, Equal(EntrySum(n, block, entry => Power(entry, p)), PowerBound(n, r, p)), Close),
        ]);
    }

    private static Formula IndexTypes() => Seq(Typed(Iota, Type), Sp, Typed(Kappa, Type), Sp,
        OpenBracket, Call("Fintype", Iota), CloseBracket, Sp,
        OpenBracket, Call("DecidableEq", Kappa), CloseBracket);

    private static Formula Dimensions(Formula n, Formula r) => Seq(Typed(n, Naturals), Sp, Typed(r, Naturals));
    private static Formula Fin(Formula size) => Call("Fin", size);
    private static Formula Labeling(Formula n, Formula r) => new Formula.TypeArrow(Fin(n), Fin(r));
    private static Formula MatrixType(Formula n) => Call("Matrix", Fin(n), Fin(n), Reals);
    private static Formula BlockMatrix(Formula c) => Call("blockMatrix", c);
    private static Formula FiberSize(Formula c, Formula b) => Call("fiberSize", c, b);
    private static Formula Objective(Formula f, Formula c) => Call("fiberObjective", f, c);
    private static Formula Stochastic(Formula matrix, Formula n) =>
        new Formula.Relation(matrix, FormulaRelationOperator.MemberOf, Call("doublyStochastic", Reals, Fin(n)));
    private static Formula BoundedRank(Formula matrix, Formula r) => AtMost(Call("rank", matrix), r);

    private static Formula EntrySum(Formula n, Formula matrix, System.Func<Formula, Formula> term)
    {
        var i = F.Id("i");
        var j = F.Id("j");
        return SumOver(i, Fin(n), SumOver(j, Fin(n), term(Apply(matrix, i, j))));
    }

    private static Formula PowerBound(Formula n, Formula r, Formula p) =>
        Add(Subtract(RealCast(r), D(1)),
            Power(Round(Add(Subtract(RealCast(n), RealCast(r)), D(1))), Subtract(D(2), p)));

    private static Formula SumOver(Formula index, Formula domain, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(index, Sp, InMacro, Sp, domain)), Sp, body);
    private static Formula Typed(Formula variable, Formula type) => Round(Seq(variable, Colon, Sp, type));
    private static Formula Quantify(Formula quantifier, Formula binders, Formula body) =>
        Seq(quantifier, Sp, binders, Comma, Sp, body);
    private static Formula Round(Formula value) => Seq(Open, value, Close);
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula RealCast(Formula value) => Typed(value, Reals);
    private static Formula Inverse(Formula value) => Power(value, new Formula.Negate(D(1)));
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
}
