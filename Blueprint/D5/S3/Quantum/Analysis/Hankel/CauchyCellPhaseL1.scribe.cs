using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellPhaseL1Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseL1";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cauchy phase averaging on integrable trace-class fields", H("Cauchy phase averaging on integrable trace-class fields"), Blocks(
            Describe.Lean(DescribeId.Create("l1-phase-average-formula"),
                DeclarationHandle.Create(Owner + ".phaseAverageL1_apply_ae"),
                H("The Bochner formula on every representative"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease")),
                Blocks(Paragraph(Text("The proof extends loning’s exponential-law formula to every finite frequency measure. Circle translations preserve Haar measure. Bochner Fubini carries equality of input representatives to equality of the averaged classes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("l1-phase-average-contraction"),
                DeclarationHandle.Create(Owner + ".phaseAverageL1_contraction"),
                H("Contraction for a probability frequency measure"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease")),
                Blocks(Paragraph(Text("Loning proved contraction for the exponential-law averaging in the book. Here conjugation and the Haar measure argument give the bound for every probability frequency measure."))),
                DescribeRole.Theorem))));
}
