using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class BalancedEvenMajorizationObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumStates/vanherstraeten2024nongaussian");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single fixed two-photon superposition strictly beats the vacuum Ky Fan 2-sum for every positive even balanced Fock attenuator.",
        H("Universal vacuum-majorization obstruction for positive even balanced Fock attenuators"),
        Blocks(
            Paragraph(Text("For every positive even environment occupation n = 2k (k >= 1) at balanced transmissivity 1/2, the vacuum output of the Fock attenuator in "), Ref(Source.Value), Text(" has binomial spectrum with central weight b = C(2k, k) / 2^(2k) and adjacent ratio r = k / (k + 1), giving Ky Fan 2-sum b(1 + r).")),
            Paragraph(Text("Evaluating the actual infinite-dimensional attenuator operator on the fixed normalized two-photon superposition (3|0> + |2>) / sqrt(10) and testing against the orthonormal pair |k> and (|k - 1> - |k + 1>) / sqrt(2) yields a trace over that two-dimensional subspace exceeding b(1 + r) by at least b / 40 > 0 for every k >= 1. Consequently, the vacuum output fails to majorize the output produced by this fixed pure input at every positive even occupation.")),
            DefNode("obstructionInput", "Fixed two-photon superposition input",
                "The normalized Fock state (3|0> + |2>) / sqrt(10) in the completed Bargmann Fock space."),
            DefNode("probeOne", "Central Fock probe vector",
                "The occupation eigenstate |k> in the completed Fock space."),
            DefNode("probeTwo", "Antisymmetric adjacent Fock probe vector",
                "The normalized antisymmetric superposition (|k - 1> - |k + 1>) / sqrt(2) orthogonal to |k> for every k >= 1."),
            ThmNode("obstructionInput_norm", "Unit norm of the two-photon superposition",
                "The fixed input vector (3|0> + |2>) / sqrt(10) has unit norm in the completed Fock space."),
            ThmNode("probe_orthonormal", "Orthonormality of the two-dimensional test frame",
                "For every k >= 1, probeOne k and probeTwo k are unit vectors with zero inner product."),
            ThmNode("balanced_even_vacuum_kyfan2_le", "Upper bound on the vacuum output Ky Fan 2-sum",
                "For every k >= 1 and every orthonormal pair u1, u2 in the completed Fock space, the sum of expectation values of the balanced 2k-photon vacuum output on u1 and u2 is at most b(1 + r), where b = C(2k, k) / 2^(2k) and r = k / (k + 1)."),
            ThmNode("balanced_even_obstruction_kyfan2_gt", "Strict excess of the two-photon output over the vacuum Ky Fan 2-sum",
                "For every k >= 1, the sum of expectation values of the balanced 2k-photon attenuator output at obstructionInput on probeOne k and probeTwo k is at least b(1 + r) + b / 40, strictly exceeding b(1 + r)."),
            ThmNode("balanced_even_strict_kyfan2_separation", "Universal strict Ky Fan 2-sum separation across all positive even occupations",
                "For every k >= 1 and every orthonormal pair u1, u2 in the completed Fock space, the two-dimensional expectation sum of the vacuum output on u1, u2 is strictly less than that of the obstructionInput output on probeOne k, probeTwo k."))));

    private static DocumentBlock DefNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("fock-balanced-even-obs-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(Source),
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock ThmNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("fock-balanced-even-obs-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(Source),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
