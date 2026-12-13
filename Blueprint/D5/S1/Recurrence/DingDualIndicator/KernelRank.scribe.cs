using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingDualIndicatorKernelRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/KernelRank.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026metaautomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding's full rational 2-kernel has rank r^2 + 3r + 3 for every positive r.",
        H("The 2-kernel rank of Ding’s dual indicator sequence"),
        Blocks(
            Node("ArxivDingRecurrence", "The integer recurrence", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Section 13, Question 4 on page 42 defines the dual indicator family. At modulus m = 2^r, "
                + "the initial values are a(0) = 0 and a(1) = 1. For every natural n, a(2n) = a(n), "
                + "and a(2n+1) = a(n) + a(n + 1{m divides a(n)}). The divisor and sequence values "
                + "are integers. The indicator contributes a natural index shift of zero or one. "
                + "At n = 0 the odd rule gives a(1) = a(0) + a(1), consistent with the initial values."),
            Node("arxivKernel2Span", "The full rational 2-kernel span", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Definition 1, equation (2.1), and item 2 on page 4 define the rank as the dimension "
                + "of the rational span of all subsequences n ↦ a(2^e n + j). The exponent e ranges "
                + "over the naturals, j ranges over Fin(2^e), and n ranges over the naturals. "
                + "The case e = 0 and j = 0 includes the original sequence. Terms are cast from "
                + "the integers into the rationals before taking the span."),
            Node("cast_b_arxivDingRecurrence", "A sequence satisfying the recurrence", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "The natural-valued construction b, cast termwise into the integers, satisfies the "
                + "stated recurrence. Strong induction on the index proves that any integer-valued "
                + "solution agrees with it. For odd indices greater than one, both permitted argument "
                + "indices are strictly smaller than the output index."),
            Describe.Lean(
                DescribeId.Create("ding-dual-indicator-quadratic-rank"),
                DeclarationHandle.Create(Prefix + "ding_q4_arxiv"),
                H("The quadratic rank law"),
                StatementSource.FromAuthor(RankStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write S(a) for arxivKernel2Span(a). For every natural r at least one "
                        + "and every integer sequence satisfying ArxivDingRecurrence(r,a), S(a) is "
                        + "finite-dimensional and has rational dimension r² + 3r + 3. Existence and "
                        + "uniqueness identify a with Ding’s b at m = 2^r. This settles Question 4 "
                        + "over its full exponent range.")),
                    Paragraph(Text("Each binary word of length e describes the suffix offset j, "
                        + "and every j smaller than 2^e has a word of that length. Leading zeroes within "
                        + "the suffix and the empty suffix are allowed. Evaluating each suffix-output "
                        + "functional on all lifted actual states produces the corresponding kernel "
                        + "sequence. The lifted states span the whole direct sum, so evaluation is "
                        + "injective on the span of the suffix functionals.")),
                    Paragraph(Text("The suffix-output kernel calculation gives nullity r − 1. "
                        + "Rank-nullity subtracts this from the lifted state's dimension r² + 4r + 2."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-dual-indicator-kernel-rank"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, DescribeRole role,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("ding-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(prose))), role);

    private static Formula RankStatement()
    {
        var r = F.Id("r");
        var a = F.Id("a");
        var span = Call("S", a);
        var dimension = Call("dim", span);
        var expression = Add(Add(new Formula.Power(r, D(2)), Multiply(D(3), r)), D(3));
        var equality = Equal(dimension, expression);
        var recurrence = Call("ArxivDingRecurrence", r, a);
        var positive = new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, r);
        var finiteRank = new Formula.Logic(Call("FiniteDimensional", span), FormulaLogicOperator.And, equality);
        var forEverySequence = All("a", F.Id("IntegerSequence"),
            new Formula.Logic(recurrence, FormulaLogicOperator.Implies, finiteRank));
        return Disp(All("r", Seq(Mathbb, Grp(F.Id("N"))),
            new Formula.Logic(positive, FormulaLogicOperator.Implies, forEverySequence)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
