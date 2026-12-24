using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.SpectralTopology;

internal sealed class RealSymmetricEigenvaluePerturbationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An entrywise perturbation bound for ordered eigenvalues of real symmetric matrices.",
        H("Real symmetric eigenvalue perturbation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-symmetric-complexification"),
                DeclarationHandle.Create(
                    "D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation.complexReindex_hermitian"),
                H("Hermitian complexification"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Reindex a real symmetric matrix along an equivalence with Fin n and cast its entries " +
                    "to ℂ. The resulting matrix is Hermitian."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Let A and Â be real symmetric matrices on a finite index type with decidable equality " +
                "and an equivalence with Fin n. If |Âᵢⱼ − Aᵢⱼ| ≤ ε for every entry, then their eigenvalues " +
                "at each matching rank k in decreasing order differ by at most nε. The proof applies " +
                "the Hermitian entrywise bound after showing that complexification preserves the ordered " +
                "eigenvalues.")))));
}
