using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCHSHUpperDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Horodecki =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating");

    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Twelve projected interval edges determine the greatest squared spin CHSH score.",
        H("The sharp maximum spin CHSH score with fixed Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("maximum-spin-chsh"),
                DeclarationHandle.Create(Prefix + "maximal_spin_chsh_squared"),
                H("Sharp maximum over the joint law"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Horodecki),
                Blocks(Paragraph(Text(
                    "Fix the two Pauli label marginals. For a character, write x and y for "
                    + "its marginal expectations. The output expectation lies between |x+y|−1 "
                    + "and 1−|x−y|. For each pair of axes, these two intervals and the other "
                    + "axis interval give an exact two-dimensional projection of the "
                    + "Bell character tetrahedron. The squared radius reaches a maximum "
                    + "on one of the four coordinate edges of the projection. "
                    + "On that edge the greater squared endpoint of the other coordinate determines "
                    + "the score. Compare all three projections and multiply by four. "
                    + "The resulting bound is attained by one joint table. In the "
                    + "prepared-singlet Pauli model both sides use the same Pauli label axes, "
                    + "and the joint label law is independent of measurement settings. "
                    + "The Horodecki criterion identifies the resulting score with "
                    + "the square of CHSH optimized over nondegenerate spin measurements."))),
                DescribeRole.Theorem)),
        []));
}
