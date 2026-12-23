using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic;

internal sealed class ColmenarejoKleinCactusRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/colmenarejoklein2026chromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Attaching one pendant leaf to each of two adjacent vertices of every cycle C_m with m≥4 gives a cactus whose two exchanged monomials have q-linear coefficients differing by exactly 2.",
        H("The total orientation chromatic quasisymmetric-function symmetry conjecture fails"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + ".claim"),
                H("The degree-one consequence of Conjecture 3.14"),
                StatementSource.FromAuthor(F.Disp(Claim())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each m≥4, take the simple graph obtained from the cycle C_m by attaching one pendant leaf at each of two adjacent cycle vertices. "
                        + "It is a cactus in the paper's sense because it has one simple cycle, so no two simple cycles share an edge. "
                        + "The coloring is a map from vertices to positive integers and is proper when adjacent vertices receive different colors. "
                        + "An orientation is acyclic when its directed relation has no nonempty directed closed walk. "
                        + "For each acyclic orientation γ and proper coloring κ, ascγ(κ) counts oriented edges whose tail color is smaller than their head color.")),
                    Paragraph(Text("The two monomials use every color 1 through m once, with the extra occurrences at colors 2 and m or at colors 1 and m. "
                        + "Claim is the q-linear equality forced by symmetry after exchanging x₁ and x₂ for every m in this registered family."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + ".result"),
                H("Uniform exact refutation"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write m=n+4. The cycle and pendant-edge model is represented with zero-based Fin colors and Bool orientations, then related to the paper's positive-integer colorings and graph orientations by compiled bijections. "
                        + "All-orientation pairs are exchanged by the color transposition 0↔1. The forbidden consistently directed cycle counts are 4m−8 for the nonconsecutive extra colors 2,m and 4m−6 for the consecutive extra colors 1,m. "
                        + "The difference of the two allowed counts is therefore 2 for every n≥0.")),
                    Paragraph(Text("Acyclicity is proved equivalent to excluding a consistently directed cycle. Mathlib's Walk.IsCycle is used directly, and every simple cycle has exactly the indexed cycle edges, so the cactus condition and the original acyclic-orientation notion are represented explicitly. "
                        + "The positive-color bijection preserves properness, multiplicities, orientations and ascent counts. Extracting coefficient 1 of the polynomial sum identifies the q-linear coefficients with the degree-one pair counts.")),
                    Paragraph(Text("The lemma uniform_q_linear_difference gives the exact identity for every cycle length n+4. The proof of result calls uniform_q_linear_difference 0 directly to contradict the equality at m=4."))),
                DescribeRole.Theorem))
        ));

    private static Formula Claim()
    {
        var m = F.Id("m");
        var n = F.Seq(F.Open, m, F.Minus, F.D(4), F.Close);
        var lhs = Coeff(n, F.D(1), F.Seq(F.Mathrm, F.Grp(F.Id("lastColor")), F.Open, n, F.Close));
        var rhs = Coeff(n, F.D(0), F.Seq(F.Mathrm, F.Grp(F.Id("lastColor")), F.Open, n, F.Close));
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [new(FormulaIdentifier.Create("m"), Nat())],
            Implies(new Formula.Relation(m, FormulaRelationOperator.GreaterThanOrEqual, F.D(4)),
                new Formula.Relation(lhs, FormulaRelationOperator.Equal, rhs)));
    }

    private static Formula Coeff(Formula n, Formula a, Formula b) =>
        F.Seq(F.Mathrm, F.Grp(F.Id("coeff")), F.Open, F.D(1), F.Comma,
            F.Mathrm, F.Grp(F.Id("paperQ")), F.Open, n, F.Comma, a, F.Comma, b, F.Close, F.Close);

    private static Formula Nat() => F.Seq(F.Mathbb, F.Grp(F.Id("N")));

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
