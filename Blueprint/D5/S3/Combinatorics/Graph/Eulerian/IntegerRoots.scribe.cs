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
                        "For a fixed labeling, assign weight t−1 to each descending arc and zero to "
                        + "each other arc. Multiplying one plus the weight over all arcs gives the "
                        + "labeling’s monomial. Expanding the product and summing over labelings gives "
                        + "one term for each arc subset F of size j. The term is N times the j-th power "
                        + "of t−1, where N counts labelings under which every arc in F descends. The "
                        + "empty subset contributes n!.")),
                    Paragraph(Text(
                        "Let S be the union of the tails and heads of F, and write s for its size. "
                        + "Extend a permutation of S to all vertices by fixing the complement, then "
                        + "precompose a full labeling with this permutation. For a fixed permutation, "
                        + "precomposition bijects the full labelings. For a fixed full labeling, "
                        + "replace its labels on S by their ranks in increasing order. Composing this "
                        + "rank bijection with the permutations of S runs through all relative orders "
                        + "on S and preserves the descent comparisons in the permuted labeling. Counting "
                        + "both ways gives N times s! equal to n! times the number of relative orders "
                        + "in which every arc of F descends. The endpoint bound gives s ≤ 2j.")),
                    Paragraph(Text(
                        "For an integer t ≤ −2, use p=2 if four divides 1−t. Otherwise, remove a "
                        + "single factor of two when 1−t is even and take a prime divisor p of the "
                        + "remaining odd integer, which is at least three. For every nonempty F "
                        + "with N nonzero, the strict factorial bound (p−1)vₚ(s!) < s and s ≤ 2j "
                        + "give vₚ(s!) < j vₚ(1−t). The counting identity then makes the valuation "
                        + "of the term at least vₚ(n!)+1. Terms with N zero are divisible by the same "
                        + "prime power. Consequently the evaluation is congruent to n! modulo that "
                        + "power, and the residue is nonzero.")),
                    Paragraph(Text(
                        "At a positive integer every monomial is positive and a finite vertex type "
                        + "admits a bijective labeling. The empty vertex type has a unique labeling "
                        + "and contributes one for every integer t. This rules out a witness at every "
                        + "finite order, including six."))),
                DescribeRole.Theorem))));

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
