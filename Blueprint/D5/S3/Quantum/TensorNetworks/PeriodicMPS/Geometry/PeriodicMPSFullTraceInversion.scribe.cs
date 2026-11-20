using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class PeriodicMPSFullTraceInversionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full tensor inversion for length-two spanning binary periodic cores",
        H("Full tensor inversion for length-two spanning binary periodic cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsfulltraceinversion-core-eq-smul-algequiv-of-traceword-eq"),
                DeclarationHandle.Create(Module + ".core_eq_smul_algEquiv_of_traceWord_eq"),
                H("Pointwise core inversion from the full amplitude"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Geometry/czaplinskimichalekseynnaeve2023umps")),
                Blocks(Paragraph(Text("At any length n ≥ 6, if the length-two words of both cores span the two-by-two bond matrices, equality of the full trace tensors determines their cores up to a common algebra automorphism and a scalar whose nth power is one. The proof blocks the ring into lengths two, two and n − 4 and recovers the letters from the ordered two-letter products. Czapliński, Michałek and Seynnaeve proved generic full-tensor inversion at n ≥ 5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("periodicmpsfulltraceinversion-weighted-invariants-of-projector-eq"),
                DeclarationHandle.Create(Module + ".weighted_invariants_of_projector_eq"),
                H("Projective recovery of weighted traces and determinants"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Geometry/czaplinskimichalekseynnaeve2023umps")),
                Blocks(Paragraph(Text("For length-two spanning cores, equality of the full projectors gives a common nonzero scalar z for the two traces and z² for the determinants and mixed trace. These are intrinsic projective invariants on the specified locus."))),
                DescribeRole.Theorem))));
}
