using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingUnequalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest marginal probabilities determine the least attainable Bell-weight negativity.",
        H("Minimum Bell-weight negativity for two Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("joint-table"), DeclarationHandle.Create(Prefix + "HasMarginals"),
                H("Joint table with two prescribed marginals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each entry is nonnegative. The row and column sums give the two specified probability vectors."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("minimum-negativity"),
                DeclarationHandle.Create(Prefix + "minimum_bell_weight_negativity"),
                H("Sharp minimum over joint tables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let a and b be the largest weights in the left and right Pauli marginals. "
                    + "For a joint table with those marginals, let q be its XOR law. The smallest value of "
                    + "max(0, max q − 1/2) is max(0, a + b − 3/2), and a joint table attains it. "
                    + "Rearrange the columns so that a chosen XOR label corresponds to the diagonal. "
                    + "A mass transfer in a two-by-two subtable lowers its diagonal sum while preserving both "
                    + "marginals whenever a positive diagonal entry has positive mass outside its row and column. "
                    + "This gives the minimum for each individual XOR label. A convex interpolation then gives "
                    + "an attaining law for the global minimum. In the prepared-singlet Pauli model the scalar "
                    + "is the negativity of the Bell-diagonal output."))),
                DescribeRole.Theorem)),
        []));
}
