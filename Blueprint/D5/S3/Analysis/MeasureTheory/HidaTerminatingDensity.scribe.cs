using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.MeasureTheory;

internal sealed class HidaTerminatingDensityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity";
    private const string MeasureModule = "D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/hida2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hida's irrational terminating positions are Euclidean dense in the initial domain.",
        H("Density of irrational terminating positions in additive Euclid"),
        Blocks(Describe.Lean(
            DescribeId.Create("hida-irrational-terminating-density"),
            DeclarationHandle.Create(Module + ".result"),
            H("Every Euclidean neighborhood meets the irrational terminating set"),
            StatementSource.FromAuthor(Disp(DensityStatement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Section 4, p. 19 asks whether the irrational terminating set is dense in "
                    + "the initial domain. Here D is the set of pairs (x, y) with 0 ≤ y ≤ x < 1. "
                    + "The set A consists of points in D whose grouped orbit reaches second "
                    + "coordinate zero after some natural number of steps, with zero steps allowed, "
                    + "and outside the image of the rational pairs. By the grouped recurrence in "
                    + "Theorem 3's proof, these starts terminate under every play that continues "
                    + "while a move is available. The distance d₂ is the square root of the sum "
                    + "of squared coordinate differences, implemented with WithLp.toLp 2.")),
                Paragraph(Text(
                    "A short move toward (1/2, 1/4) stays inside the original ball and makes "
                    + "all three domain inequalities strict. The strict conditions and the ball "
                    + "are open, so they admit a rational pair. Multiplying its two coordinates "
                    + "by a common denominator gives integer numerators. At a positive second "
                    + "coordinate, the grouped step preserves the grid and replaces the second "
                    + "numerator by a strictly smaller nonnegative one.")),
                Paragraph(Text(
                    "At a terminal point (t₀, 0), vary t in (t, 0). Invert a branch with digit k "
                    + "by sending (u, v) to (1 + v − ku, u). Near the reference parameter the "
                    + "predecessor stays strictly interior and its remainder equals v. The "
                    + "condition 0 ≤ v < u guarantees that its ceiling digit is k, even when "
                    + "v is zero. Induction on the second numerator gives a continuous curve "
                    + "through the rational start whose grouped iterates reach (t, 0).")),
                Paragraph(Text(
                    "Continuity keeps nearby curve points in the original ball. Choose an "
                    + "irrational parameter t there. The grouped step sends rational pairs to "
                    + "rational pairs, so a rational starting pair could never reach (t, 0)."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("hida-2026-additive-euclid-terminating-density"),
                ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(MeasureModule))]));

    private static Formula DensityStatement()
    {
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var plane = new Formula.Power(reals, D(2));
        var p = F.Id("p");
        var q = F.Id("q");
        var e = F.Id("e");
        var distance = new Formula.Apply(new Formula.Subscript(F.Id("d"), D(2)), [p, q]);
        var witness = new Formula.Logic(In(q, F.Id("A")), FormulaLogicOperator.And, Lt(distance, e));
        return Quantify(FormulaQuantifier.ForAll, "p", plane,
            Implies(In(p, F.Id("D")), Quantify(FormulaQuantifier.ForAll, "e", reals,
                Implies(Lt(D(0), e), Quantify(FormulaQuantifier.Exists, "q", plane, witness)))));
    }

    private static Formula Quantify(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula In(Formula value, Formula set) =>
        new Formula.Relation(value, FormulaRelationOperator.MemberOf, set);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
