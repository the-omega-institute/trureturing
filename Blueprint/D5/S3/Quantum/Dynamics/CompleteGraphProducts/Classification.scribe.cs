using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class ClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cartesian and direct products of up to three complete graphs have equivalent sedentariness.",
        H("Sedentariness of products of up to three complete graphs"),
        Blocks(
            Paragraph(Text("Meagher, Monterde and Nguyen ask in §9, p. 27, “Is it the case that the Cartesian product "
                + "of complete graphs is sedentary if and only if their direct product is?”")),
            Paragraph(Text("The theorem covers every ordered family of zero, one, two or three complete graphs, with "
                + "orders at least two and with repetitions allowed. The empty product is the singleton "
                + "edgeless graph with return amplitude one. Each graph is called sedentary if at each vertex "
                + "there is a positive real lower bound on the modulus of the diagonal of exp(itA) for every "
                + "positive real time. This uses the adjacency matrix A and the amplitude modulus.")),
            Paragraph(Text("The Cartesian walk factors into the individual complete graph walks. The direct triple "
                + "proof uses a uniform lower bound of 1/59 for the pair return modulus when both orders "
                + "are at least three, the strict signed dominance and common divisor tests, and the "
                + "checked reciprocal polynomial certificates. A factor of order two produces a "
                + "positive-time zero in both products.")),
            Paragraph(Text("The source asks about arbitrary finite families. The direct product with four or more "
                + "factors of orders at least three and no common divisor of the shifted orders is outside "
                + "this theorem.")),
            Paragraph(Text("In the formula, V(f) is the vertex type, O(f) is the list of shifted orders, and C(f) and "
                + "D(f) are the Cartesian and direct products. S(G,u) is the positive-time sedentariness "
                + "predicate defined above.")),
            Describe.Lean(
                DescribeId.Create("complete-family-sedentariness"),
                DeclarationHandle.Create(Module + ".complete_family_sedentariness"),
                H("Sedentariness of products of up to three complete graphs"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Forall, F.Sp, F.Id("f"), F.Colon, F.Sp, F.Id("CompleteFamily"), F.Comma, F.Sp,
                    Par(F.Seq(F.Forall, F.Sp, F.Id("a"), F.Sp, F.InMacro, F.Sp, Call("O", "f"),
                        F.Comma, F.Sp, F.D(1), F.Sp, F.Le, F.Sp, F.Id("a"))),
                    F.Sp, F.Rightarrow, F.Sp,
                    Par(F.Seq(AtAllVertices("C"), F.Sp, F.Leftrightarrow, F.Sp, AllOrders())),
                    F.Sp, F.Land, F.Sp,
                    Par(F.Seq(AtAllVertices("D"), F.Sp, F.Leftrightarrow, F.Sp, AllOrders()))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

    private static Formula Call(string function, params string[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(function), [.. System.Array.ConvertAll(arguments, value => F.Id(value))]);

    private static Formula Par(Formula formula) => F.Seq(F.Open, formula, F.Close);

    private static Formula AtAllVertices(string graph) => Par(F.Seq(
        F.Forall, F.Sp, F.Id("u"), F.Sp, F.InMacro, F.Sp, Call("V", "f"), F.Comma, F.Sp,
        new Formula.FunctionCall(FormulaIdentifier.Create("S"), [Call(graph, "f"), F.Id("u")])));

    private static Formula AllOrders() => Par(F.Seq(
        F.Forall, F.Sp, F.Id("a"), F.Sp, F.InMacro, F.Sp, Call("O", "f"), F.Comma, F.Sp,
        F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")));

}
