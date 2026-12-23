using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCHSHDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Horodecki =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating");

    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single Pauli coupling attains the smallest squared spin CHSH score.",
        H("The sharp minimum spin CHSH score with fixed Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("minimum-spin-chsh"),
                DeclarationHandle.Create(Prefix + "optimal_spin_chsh_squared"),
                H("Sharp minimum over the joint law"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Horodecki),
                Blocks(Paragraph(Text(
                    "Fix the left and right Pauli label marginals. For a nontrivial character, write "
                    + "x and y for its marginal expectations and let A be max(0, |x| + |y| − 1). "
                    + "Over all feasible XOR laws, the smallest squared score is four times the largest "
                    + "sum of two of the squared A values. One joint table attains that score "
                    + "and the absolute value A on each of the three axes. "
                    + "The three-cut criterion supplies a joint table for the clipped character vector. "
                    + "Each clipped coordinate has the smallest possible absolute value. This lets one "
                    + "simultaneous witness minimize the largest two-axis sum. In the prepared-singlet "
                    + "Pauli model the joint label law is independent of the measurement settings. "
                    + "For each such law the Horodecki criterion gives the optimized nondegenerate "
                    + "spin CHSH score. Squaring this optimized value gives the score minimized here."))),
                DescribeRole.Theorem)),
        []));
}
