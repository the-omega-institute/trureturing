using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class PerronComponentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/PerronComponents";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Spectral radius and positive Perron weights of strongly connected principal blocks.",
            "evidence-not-specified-by-formal-manifest"),
        H("Strongly connected blocks and positive Perron vectors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contact-reach"),
                DeclarationHandle.Create(Module + ".contactReach"),
                H("Reachability in a positive-entry graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a finite matrix A, reachability is the reflexive transitive closure of the directed positive-entry relation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("contact-component"),
                DeclarationHandle.Create(Module + ".contactComponent"),
                H("The strongly connected block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The component of i consists of all vertices reachable from i and able to reach i."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("component-matrix"),
                DeclarationHandle.Create(Module + ".componentMatrix"),
                H("Principal matrix on a component"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Restrict rows and columns of A to the subtype of vertices of a finite state set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-contact-component"),
                DeclarationHandle.Create(Module + ".mem_contactComponent"),
                H("Mutual reachability criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A vertex j belongs to the component of i exactly when each reaches the other in the positive-entry graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-component-radius-le-contact-radius"),
                DeclarationHandle.Create(Module + ".signedComponentRadius_le_contactRadius"),
                H("No component exceeds the core radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive k and every signed-core vertex, the radius of its strongly connected principal block is at most the full contact radius."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-signed-component-radius-eq-contact-radius"),
                DeclarationHandle.Create(Module + ".exists_signedComponentRadius_eq_contactRadius"),
                H("A component attains the full radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive k, some signed-core vertex has a strongly connected principal block of radius equal to the contactRadius(k). A finite nonnegative matrix has a maximal-modulus eigenvalue carried by a strongly connected block, and the signed and folded radii agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-positive-perron-of-reach"),
                DeclarationHandle.Create(Module + ".exists_positive_perron_of_reach"),
                H("Positive Perron vector from reachability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On a nonempty finite index type, assume A has nonnegative real entries, every ordered pair of indices is connected by positive-entry reachability, and its real spectral radius is positive. Then there is a strictly positive vector v with Av = realRadius(A)·v. Normalize the matrix to radius one and use reachability to turn the spectral weight into a positive fixed vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("component-reach"),
                DeclarationHandle.Create(Module + ".component_reach"),
                H("Reachability inside a component"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Vertices of a strongly connected component reach one another using the positive-entry relation of the principal block, since the intermediate vertices belong to that same component."))),
                DescribeRole.Theorem))));
}
