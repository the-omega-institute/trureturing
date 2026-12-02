using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum;

internal sealed class SuilODistanceSpectrumRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/osuil2026threedistanceeigenvalues");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A punctured binary cube refutes the proposed classification of connected graphs with a zero middle distance eigenvalue and unequal transmissions.",
        H("Suil O’s Section 4 question is refuted"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("suil-o-section-four-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed two-graph classification"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(F.Id("claim"),
                    FormulaLogicOperator.Iff, Par(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section 4, printed page 10, asks whether every finite connected simple graph "
                    + "with exactly three distinct distance eigenvalues, middle eigenvalue zero, "
                    + "and unequal transmissions is isomorphic to G₃₆ or G₅₅. The real distance "
                    + "matrix D uses shortest-path edge counts, and transmission τ is its row sum. "
                    + "The named graphs are the switches of the six-by-six lattice graph along a "
                    + "column and of the triangular graph on eleven points along the pairs through "
                    + "one point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("suil-o-section-four-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A counterexample from the binary cube"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Delete selected free affine orbits of the even zero-sum binary code on the "
                    + "256 field coordinates, at weights 118, 120, and 122. Character averaging "
                    + "and a bound on words fixed by nonidentity affine maps supply the required "
                    + "orbits. The deleted words have pairwise Hamming distance at least four, "
                    + "so every pair of surviving vertices still has a Hamming geodesic. "
                    + "Affine symmetry fixes the column sums and off-diagonal products of the "
                    + "surviving sign matrix. A rank-one shift of the compressed distance "
                    + "operator yields eigenvalues −c, 0, and 256c with multiplicities "
                    + "256, n − 257, and 1, respectively, for c > 0 and n > 257. "
                    + "Surviving words of different weights have unequal transmissions, and "
                    + "the order excludes both named graphs."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("suil-o-2026-nonregular-distance-spectrum"), ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var a = F.Id("a");
        var b = F.Id("b");
        var x = F.Id("x");
        var y = F.Id("y");
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var distance = new Formula.Apply(F.Id("D"), [graph]);
        var eigenvalues = Seq(OpenBrace, D(0), Comma, Sp, a, Comma, Sp, b, CloseBrace);
        var spectrum = Ex("a", real, Ex("b", real,
            Logic(Seq(a, Lt, D(0)), FormulaLogicOperator.And,
                Logic(Seq(D(0), Lt, b), FormulaLogicOperator.And,
                    Equal(Call("spectrum", real, distance), eigenvalues)))));
        var unequal = Ex("x", vertices, Ex("y", vertices,
            Seq(new Formula.Apply(Seq(Tau, Underscore, Grp(graph)), [x]), Sp, Neq, Sp,
                new Formula.Apply(Seq(Tau, Underscore, Grp(graph)), [y]))));
        var named = Logic(Call("Nonempty", Call("GraphIso", graph, Seq(F.Id("G"), Underscore, Grp(D(3, 6))))),
            FormulaLogicOperator.Or,
            Call("Nonempty", Call("GraphIso", graph, Seq(F.Id("G"), Underscore, Grp(D(5, 5))))));
        var graphs = All("G", Call("SimpleGraph", vertices),
            Logic(Call("Connected", graph), FormulaLogicOperator.Implies,
                Logic(spectrum, FormulaLogicOperator.Implies,
                    Logic(unequal, FormulaLogicOperator.Implies, named))));
        return All("V", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", vertices), CloseBracket, Comma, Sp,
            OpenBracket, Call("DecidableEq", vertices), CloseBracket, Comma, Sp, graphs));
    }

    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Par(left), op, Par(right));
}
