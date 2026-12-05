using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class MellaPasotti27RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/mellapasotti2024extendeddomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every extended irregular dominating labelling of the 27-vertex path uses at least 16 labels.",
        H("The 27-vertex path refutes Mella and Pasotti's Conjecture 6.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("mella-pasotti-labels"),
                DeclarationHandle.Create(Prefix + "HasLabeling"), H("Extended irregular dominating labelling"),
                StatementSource.FromAuthor(Disp(LabelingFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 1.1 and the convention immediately after it apply to the path on n vertices. "
                    + "The embeddings c and l enumerate k distinct labelled vertices and assign distinct natural-number labels. "
                    + "The existence of a zero label and injectivity of l give exactly one zero label. "
                    + "Each vertex v is covered when its graph distance from at least one labelled vertex equals that vertex's label."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mella-pasotti-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Conjecture 6.2 at n = 27"),
                StatementSource.FromAuthor(Disp(ClaimFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At n = 27 the ordinary branch of Conjecture 6.2 gives the ceiling of (27 + 3)/2, which is 15. "
                    + "IsLeast asserts that 15 is an attained size and is at most every attained size."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mella-pasotti-result"),
                DeclarationHandle.Create(Prefix + "result"), H("The proposed minimum of 15 is impossible"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assign each vertex to one labelled centre that covers it. A centre with positive label g can own at most the two endpoints at offsets minus g and plus g. "
                    + "The capacity bound forces 15 active centres, with labels 1 through 11 all owning two endpoints and exactly one of labels 12 and 13 owning two. "
                    + "Up to reflection, the remaining matching problem has four initial states. If only label 13 is two-sided among the top labels, its endpoints are 0 and 26. "
                    + "If only label 12 is two-sided among them, its endpoints are 0 and 24 or endpoints 1 and 25, up to reflection. "
                    + "When both top labels are two-sided on the path, their overlapping endpoints reserve 0, 24 and 26 and use centres 12 and 13, up to reflection. "
                    + "In each state the search exhausts placements of labels 11 through 1 with disjoint endpoints and distinct centres. "
                    + "The resulting obstruction excludes all labellings with at most 15 labels."))),
                DescribeRole.Theorem))));

    private static Formula LabelingFormula()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var i = F.Id("i");
        var v = F.Id("v");
        var indices = Call("Fin", k);
        var vertices = Call("Fin", n);
        var distance = Call("dist", Call("pathGraph", n), Call("c", i), v);
        return Bind(FormulaQuantifier.ForAll, "n", Nat,
            Bind(FormulaQuantifier.ForAll, "k", Nat,
                new Formula.Logic(Call("HasLabeling", n, k), FormulaLogicOperator.Iff,
                    Bind(FormulaQuantifier.Exists, "c", Embedding(indices, vertices),
                        Bind(FormulaQuantifier.Exists, "l", Embedding(indices, Nat),
                            new Formula.Logic(
                                Bind(FormulaQuantifier.Exists, "i", indices,
                                    Equal(Call("l", i), D(0))),
                                FormulaLogicOperator.And,
                                Bind(FormulaQuantifier.ForAll, "v", vertices,
                                    Bind(FormulaQuantifier.Exists, "i", indices,
                                        Equal(distance, Call("l", i))))))))));
    }

    private static Formula ClaimFormula()
    {
        var sizes = Seq(OpenBrace, F.Id("k"), Colon, Sp, Nat, Sp, Mid, Sp,
            Call("HasLabeling", D(2, 7), F.Id("k")), CloseBrace);
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Call("IsLeast", sizes, D(1, 5)));
    }

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Embedding(Formula domain, Formula codomain) => Call("Embedding", domain, codomain);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula lhs, Formula rhs) =>
        new Formula.Relation(lhs, FormulaRelationOperator.Equal, rhs);
}
