using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class CsikvariConjecture74Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/csikvari2026improvingjackson");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-edge matching has a smaller permutation Tutte product than the four-vertex path.",
        H("Csikvári’s Conjecture 7.4"),
        Blocks(
            Describe.Lean(DescribeId.Create("csikvari-74-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Proposed minimum"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The two fibers of the Boolean map s give the parts. IsBipartition requires every edge to cross these parts. The next premise gives every vertex a neighbor. A bijection with Fin of the vertex count represents a labeled graph on any finite carrier.")),
                    Paragraph(Text("In Definition 2.1, a vertex is active when its rank exceeds the rank of every neighbor. For each permutation, the false and true fibers contribute the exponents of x and y, respectively. The evaluation sums these monomials and divides by the factorial of the vertex count. Ranks are zero-based and powers are natural, including a zero base raised to exponent zero.")),
                    Paragraph(Text("The objective is the product of the evaluations at (2,0) and (0,2) with the given label. The proposed graph attaches a distinct new leaf to each vertex of the complete bipartite graph with parts of size k. The old vertices keep their parts and each leaf takes the opposite part. The label maps these vertices bijectively to Fin of 4k."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("csikvari-74-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation at k = 1"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The proposed graph at k = 1 has the path 2–0–1–3. The comparison graph has the two edges 2–0 and 1–3. Both graphs have parts {0,3} and {1,2}, and every vertex has a neighbor.")),
                    Paragraph(Text("For the path, the activity pairs (1,0), (0,1), (2,0), (0,2), and (1,1) occur 4, 4, 5, 5, and 6 times among the 24 vertex orders. Each evaluation is (4·2 + 5·4)/24 = 7/6. For the matching, the pairs (2,0), (0,2), and (1,1) occur 6, 6, and 12 times, giving both evaluations equal to 1. Thus the product for the path exceeds the product for the matching by 13/36.")),
                    Paragraph(Text("The Lean proof evaluates the two permutation averages over all 24 vertex orders. It transfers the matching to Fin 4 by reindexing the permutations along the label bijection, which preserves the activity counts in both parts."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula ClaimBody()
    {
        Formula k = F.Id("k"), g = F.Id("G"), s = F.Id("s"), v = F.Id("v"), w = F.Id("w");
        Formula vertices = Call("Fin", Seq(D(4), Sp, Times, Sp, k));
        Formula noIsolates = All("v", vertices, Exists("w", vertices, Call("Adj", g, v, w)));
        Formula comparison = new Formula.Relation(
            Call("objective", Call("proposed", k), Call("proposedSide", k), Call("vertexLabel", k)),
            FormulaRelationOperator.LessThanOrEqual, Call("objective", g, s, Call("refl", vertices)));
        return All("k", Seq(Mathbb, Grp(F.Id("N"))),
            All("G", Call("SimpleGraph", vertices),
                All("s", Seq(vertices, Sp, To, Sp, F.Id("Bool")),
                    Implies(Call("IsBipartition", g, s),
                        Implies(Parenthesized(noIsolates), comparison)))));
    }
}
