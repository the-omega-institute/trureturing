using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class IntegerRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/celano2025eulerian");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Digraph Eulerian polynomials have no integer roots outside zero and minus one.",
            "external-open-problem-resolution"),
        H("Integer roots of digraph Eulerian polynomials"),
        Blocks(
            Paragraph(Text(
                "Question 6.5 of Kyle Celano, Nicholas Sieger and Sam Spiro asks whether a finite "
                + "digraph can have an integer Eulerian root outside zero and minus one. "
                + "The question is on page 34 of the versioned preprint. "
                + "<https://arxiv.org/pdf/2309.07240v2#page=34> · <https://doi.org/10.5070/C65165026>")),
            Describe.Lean(DescribeId.Create("digraph-eulerian-evaluation"),
                DeclarationHandle.Create(Module + ".eulerianEval"), H("Eulerian evaluation"),
                StatementSource.FromAuthor(Disp(EvaluationFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The sum ranges over actual bijections σ from the vertex type to Fin(card(V)). "
                    + "Each exponent counts the arcs whose head label is strictly smaller than its tail label. "
                    + "The paper uses labels from 1 through card(V). Adding one preserves their order, "
                    + "and transporting vertices along a bijection carries both labelings and ordered arcs. "
                    + "The arc finset represents each ordered arc once and permits both directions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("digraph-eulerian-root-claim"),
                DeclarationHandle.Create(Module + ".claim"), H("The witness asked for in Question 6.5"),
                StatementSource.FromAuthor(Disp(ClaimFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The proposition asks for a loopless arc set and an integer evaluation that vanishes "
                    + "outside the two allowed values. The vertex count ranges over all natural numbers, "
                    + "including zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("digraph-eulerian-root-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("Integer roots are confined to zero and minus one"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Call("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Expand the labeling sum around 1. For an arc subset F of size j, let N count "
                        + "the labelings that make every arc in F descend. Its expansion term is N times "
                        + "the j-th power of t−1. The empty subset contributes n!. If F uses s vertices, "
                        + "each compatible relative order extends in n!/s! ways. Thus N times s! equals "
                        + "n! times the number of compatible relative orders, with s at most 2j.")),
                    Paragraph(Text(
                        "For t at most −2, choose an odd prime p dividing 1−t, or choose p=2 when "
                        + "1−t is divisible by four. For a nonempty subset with nonzero N, the strict "
                        + "factorial valuation bound gives vₚ(s!) < j vₚ(1−t). Each nonempty term "
                        + "is therefore divisible by the prime power with exponent vₚ(n!)+1, "
                        + "while n! is nonzero modulo that power. At positive integers the sum is "
                        + "positive. At order zero it equals one.")),
                    Paragraph(Text(
                        "Lean checks the all-orders proof against pinned Mathlib. The declaration is unfrozen."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The registered event in issue #36968 asks for a witness on exactly six vertices. "
                + "The all-orders theorem applies at n=6. The separate exhaustive computation covered "
                + "21,480 orientation isomorphism classes after factoring out antiparallel pairs. "
                + "<https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297339348> "
                + "· <https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297589240>")),
            Paragraph(Text(
                "The factorial congruence proof is publicly recorded in issue #36968. The bounded "
                + "citation search documented in the literature note found no earlier settlement. "
                + "Publication priority remains unverified. "
                + "<https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892>")))));

    private static Formula EvaluationFormula()
    {
        var vertexType = F.Id("V");
        var arcs = F.Id("E");
        var t = F.Id("t");
        var labeling = SigmaLower;
        var arc = F.Id("a");
        var descents = Seq(Lvert, OpenBrace, arc, Sp, InMacro, Sp, arcs, Sp, Bar, Sp,
            Seq(labeling, Open, arc, Dot, D(2), Close), Sp, Lt, Sp,
            Seq(labeling, Open, arc, Dot, D(1), Close), CloseBrace, Rvert);
        var labelingType = Seq(vertexType, Sp, Equiv, Sp, Call("Fin", Call("card", vertexType)));
        return Seq(Forall, Sp, Binder(vertexType, F.Id("Type")), Sp,
            OpenBracket, Call("Fintype", vertexType), CloseBracket, Sp,
            Binder(arcs, ArcSet(vertexType)), Sp, Binder(t, Mathbb, Grp(F.Id("Z"))), Comma, Sp,
            Call("eulerianEval", arcs, t), Sp, Eq, Sp,
            Sum, Underscore, Grp(labeling, Colon, Sp, labelingType), Sp,
            t, Caret, Grp(descents));
    }

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var arcs = F.Id("E");
        var t = F.Id("t");
        var arc = F.Id("a");
        return Seq(Call("claim"), Sp, Iff, Sp, Exists, Sp, Binder(n, Mathbb, Grp(F.Id("N"))), Sp,
            Binder(arcs, ArcSet(Call("Fin", n))), Sp, Binder(t, Mathbb, Grp(F.Id("Z"))), Comma, Sp,
            Open, Forall, Sp, arc, Sp, InMacro, Sp, arcs, Comma, Sp,
            arc, Dot, D(1), Sp, Neq, Sp, arc, Dot, D(2), Close, Sp, Land, Sp,
            t, Sp, Neq, Sp, D(0), Sp, Land, Sp, t, Sp, Neq, Sp, Minus, D(1), Sp, Land, Sp,
            Call("eulerianEval", arcs, t), Sp, Eq, Sp, D(0));
    }

    private static Formula ArcSet(Formula vertexType) =>
        Call("Finset", Seq(vertexType, Sp, Times, Sp, vertexType));

    private static Formula Binder(Formula name, params Formula[] type) =>
        Seq(Open, name, Colon, Sp, Seq(type), Close);

    private static Formula Call(string name, params Formula[] arguments)
    {
        if (arguments.Length == 0)
            return Seq(Operatorname, Grp(F.Id(name)));

        return Seq(Operatorname, Grp(F.Id(name)), Open,
            Seq(arguments.SelectMany((argument, index) =>
                index == 0 ? new[] { argument } : new[] { Comma, Sp, argument }).ToArray()), Close);
    }
}
