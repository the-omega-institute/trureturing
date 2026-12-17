using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class UnitCellModulationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/UnitCellModulation";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Plane-wave modulation in the unit cell",
        H("Plane-wave modulation in the unit cell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-rotation-unitary-ae"),
                DeclarationHandle.Create(Owner + ".rotationUnitary_ae"),
                H("Modulation is multiplication by an exponential"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("On a finite cell, multiplication by a unit complex exponential acts on " +
                        "representatives almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-constant-wave-ae"),
                DeclarationHandle.Create(Owner + ".constantWave_ae"),
                H("The constant wave has representative one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The canonical vector in the unit cell is represented by the constant " +
                        "function one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-constant-wave-norm"),
                DeclarationHandle.Create(Owner + ".constantWave_norm"),
                H("The constant wave has norm one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The measure of the open unit cell is one, so the L² norm of the constant " +
                        "wave is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-wave-ae"),
                DeclarationHandle.Create(Owner + ".unitCellWave_ae"),
                H("The modulated wave is the corresponding plane wave"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Applying modulation to the constant wave gives the exact exponential " +
                        "representative almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-wave-norm"),
                DeclarationHandle.Create(Owner + ".unitCellWave_norm"),
                H("Every unit-cell plane wave has norm one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The modulation is an isometry and the constant wave has norm one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-modulation-lipschitz"),
                DeclarationHandle.Create(Owner + ".unit_modulation_lipschitz"),
                H("Unit-cell modulation is Lipschitz in its frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The distance of two exponential multipliers is bounded by the frequency " +
                        "difference times the coordinate, which is at most one on the cell."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-projection-norm"),
                DeclarationHandle.Create(Owner + ".unitCellProjection_norm"),
                H("The plane-wave projection has trace norm one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The trace norm of the rank-one operator is the product of the two vector " +
                        "norms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-projection-lipschitz"),
                DeclarationHandle.Create(Owner + ".unitCellProjection_lipschitz"),
                H("Plane-wave projections are trace-norm Lipschitz"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Expanding the difference of the two rank-one operators gives two terms, " +
                        "each bounded by the frequency difference."))),
                DescribeRole.Theorem))));
}
