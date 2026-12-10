using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class CayleyProductDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Quantum/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two factor exponentials with row shifts of orders two and three give 30 ordered transfers on one six-element orbit.",
        H("Cartesian products of oriented Cayley walks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("product-assembly"),
                DeclarationHandle.Create(Prefix + "six_vertex_mst"),
                H("Product transfer with two factor shifts"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"), Open, F.Id("t"), Close, Eq, F.Id("M"), Underscore, Grp(Open, F.Id("q"), Comma, F.Id("d"), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take a generating oriented connection set in each finite group and assume the first group is " +
                        "nonabelian. The union of the two axes in the product is oriented and generates the whole " +
                        "product. The actual signed adjacency consists of the two lifted factor adjacencies. They " +
                        "commute, so the product exponential at a common positive time t is the Kronecker product of " +
                        "their exponentials.")),
                    Paragraph(Text("If those factor exponentials are the row shifts for q of order two and d of order three, " +
                        "their product shift has order six. The column at x moves to x(q,d)⁻¹. For distinct powers " +
                        "indexed by i and j choose n = (i−j) mod 6 in {1,2,3,4,5}. At time nt the source column is " +
                        "sent to the target column with phase +1, for each of the 30 ordered pairs."))),
                DescribeRole.Theorem)),
        []));
}
