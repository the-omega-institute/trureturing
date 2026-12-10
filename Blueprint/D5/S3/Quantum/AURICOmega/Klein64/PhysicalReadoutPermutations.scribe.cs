using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64;

internal sealed class PhysicalReadoutPermutationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical permutations of squared-modulus readouts",
        H("Physical permutations of squared-modulus readouts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-ordered-cell-permutations"),
                DeclarationHandle.Create(Owner + ".realizable_iff"),
                H("Which ordered-cell permutations admit a density output"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every input density the output is a density with the prescribed permutation of its squared-modulus readout exactly when the diagonal slots give one common basis permutation and the off-diagonal slots have the corresponding unordered endpoints.")),
                    Paragraph(Text("The basis probe forces each diagonal slot to remain diagonal. A balanced pair probe forces every off-diagonal output slot to use the two image labels. Basis conjugation produces the desired readouts, and the two orientations of each unordered edge have equal weights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-ordered-cell-fixed-slots"),
                DeclarationHandle.Create(Owner + ".fixed_cell_count"),
                H("Fixed ordered cells under a permutation whose cube is the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume the cell permutation uses the same basis permutation at both endpoints, allowing directions of unordered edges to reverse. If its cube is the identity, a cell is fixed exactly when its two basis labels are fixed. The cube condition rules out reversing the two directions of an edge whose endpoints are fixed. The number of fixed ordered cells is the square of the number of fixed basis labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eight-labels-fixed-slots"),
                DeclarationHandle.Create(Owner + ".realizable_order_three_fixed_slots"),
                H("Fixed slots of a realizable permutation on eight labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On eight labels a realizable permutation whose cube is the identity fixes four, twenty-five, or sixty-four ordered slots. Its basis permutation consists of fixed points and disjoint three-cycles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-uniform-probe-entries"),
                DeclarationHandle.Create(Owner + ".uniform_probe_entries"),
                H("A uniform pure probe on a label set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each nonempty finite set of labels, there is a positive semidefinite, trace-one probe with entries equal to the reciprocal set size on its Cartesian square. All other entries are zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-positive-purity"),
                DeclarationHandle.Create(Owner + ".density_purity_positive"),
                H("A density has strictly positive purity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A trace-one positive semidefinite matrix is nonzero, so its squared Frobenius norm and the real trace of its square are positive."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-symmetric-readout"),
                DeclarationHandle.Create(Owner + ".readout_eq_reversed"),
                H("Reversing a cell preserves its readout"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two orientations of a cell have equal normalized squared-entry weights for a positive semidefinite matrix."))),
                DescribeRole.Theorem))));
}
