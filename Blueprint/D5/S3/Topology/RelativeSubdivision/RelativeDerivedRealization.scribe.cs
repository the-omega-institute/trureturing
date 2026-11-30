using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.RelativeSubdivision;

internal sealed class RelativeDerivedRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Realization of relative derived subdivision",
        H("Realization of relative derived subdivision"),
        Blocks(
            Theorem("relative-derived-homeomorphism", "realizationHomeomorph",
                "Relative derived subdivision realizes the original complex",
                "Split the weights of retained faces among their old vertices. "
                + "Keep all exterior flag weights. The composite recovers ordinary barycentric "
                + "coordinates, and each old part can be represented by a flag of its subfaces."),
            Theorem("relative-derived-retained-base", "realizationHomeomorph_mem_base_iff",
                "The homeomorphism preserves the retained subcomplex",
                "A point belongs to the retained subcomplex precisely when all its exterior "
                + "weights vanish."),
            Theorem("relative-derived-cone-contractibility", "contractibleSpace_relativeCone",
                "A relative derived cone has contractible realization",
                "Transport the continuous cone contraction through the relative realization "
                + "homeomorphism."))));

    private static DocumentBlock Theorem(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
