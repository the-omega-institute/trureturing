using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class EqualEdgeFrameTransportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/EqualEdgeFrameTransport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational equal-edge signed normal frame transport and its parity mode kernel.",
        H("The full equal-edge normal graph and signed two-edge frame mode"),
        Blocks(
            Describe.Lean(DescribeId.Create("equal-edge-normal-data"),
                DeclarationHandle.Create($"{Module}.equal_edge_normal_data"),
                H("The six normal numerators and their exact matching acute edge dots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two waist registers 15i,15j and four intermediate registers "
                    + "(±9,8,8,±4) have squared norms 225 and all eight selected adjacent dots 120."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-edge-based-square-products"),
                DeclarationHandle.Create($"{Module}.based_square_products"),
                H("The four exact coherent relative square holonomy numerators"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The chronological left rotor products, conjugated into the common based tangent gauge, "
                    + "have a common positive multiplier 6750² and numerators (529,0,0,0), "
                    + "(513,−124,0,36), (448,0,−279,−36) and (432,−124,−279,0)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-edge-spin-norms"),
                DeclarationHandle.Create($"{Module}.relative_spin_norms"),
                H("Common squared normalization tag for the four spin numerators"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All four based numerators have squared norm 529²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-edge-spin-parallelogram"),
                DeclarationHandle.Create($"{Module}.relative_spin_parallelogram"),
                H("The exact quaternion parallelogram relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two diagonally opposite numerator sums coincide, c0+c3=c1+c2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-edge-signed-mode-kernel"),
                DeclarationHandle.Create($"{Module}.signed_mode_kernel"),
                H("The fixed parity-signed linear frame mode has zero conditional numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coefficients −j,j,j,−j sum to zero, and so do their products with the four respective "
                    + "signed reference spin numerators. These are the two conditional frame averaging identities."))),
                DescribeRole.Theorem)
        )));
}
