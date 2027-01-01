using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes.WSS;

internal sealed class ParityRankBaselineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/WSS/ParityRankBaseline.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unconditional principal rank defect for the literal complementary WSS matrix. This is the native finite-field step of the strengthened written density argument.",
        H("A rank baseline independent of the alternating harmonic null"),
        Blocks(
            Entry("same-parity-sum", "intPower_same_parity", "The interval harmonic correction depends only on parity", "Equal parity identifies the finite integer sample sets, for any reciprocal-power exponent and any endpoints.", DescribeRole.Theorem),
            Entry("split", "split_rank_same_parity", "Split principal rank without the harmonic null", "Every same-parity split-admissible set has reduced complementary rank at most the literal split interval cardinality, for every prime at least seven of the indicated type.", DescribeRole.Theorem),
            Entry("inert", "inert_rank_same_parity", "Inert principal rank without the harmonic null", "Every same-parity inert-admissible set has reduced complementary rank at most the literal inert interval cardinality, for every prime at least seven of the indicated type.", DescribeRole.Theorem),
            Entry("select", "select", "Matrix that selects rows along an index map", "The rectangular matrix has a single one in each selected row and zeros otherwise.", DescribeRole.Definition),
            Entry("select-rank", "select_rank", "Full row rank of an injective selector", "The selector multiplied by its transpose is the identity, so its rank is the number of selected indices.", DescribeRole.Theorem),
            Entry("principal-upper", "rank_principal_upper", "Ambient rank loss bound by two deleted index counts", "The two applications of the rank product lower bound show that a principal rank upper bound plus twice the number of omitted indices bounds the ambient rank.", DescribeRole.Theorem),
            Entry("reduced-equality", "reduced_rank_eq", "Actual rational reduction has the field companion rank", "The unit-denominator conditions identify the reduced rational entries with the actual finite-field companion entries.", DescribeRole.Theorem),
            Entry("scaled-split", "split_scaled_ambient_rank", "Unconditional ambient split rank bound after exact integer scaling", "For an arbitrary ambient integer matrix having the exact diagonally scaled companion on a same-parity split-admissible principal set, the reduced ambient rank plus twice that principal size is at most the split sample cardinality plus twice the ambient size. No Wall–Sun–Sun assumption is made.", DescribeRole.Theorem),
            Entry("scaled-inert", "inert_scaled_ambient_rank", "Unconditional ambient inert rank bound after exact integer scaling", "For the inert residue class the corresponding sample-cardinality bound has the same form. Its analytic density consequence in the source-theory is written mathematics, not certified by this native module.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("wss-parity-rank-baseline-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
