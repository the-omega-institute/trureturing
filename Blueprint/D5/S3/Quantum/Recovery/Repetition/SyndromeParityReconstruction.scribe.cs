using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class SyndromeParityReconstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.";

    private static AssessedProvenance CoherentNoise() => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A stochastic reconstruction of the full syndrome from its measured parity has an exact angle criterion.",
        H("Reconstructing the full repetition syndrome from one parity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("repetition-parity-reconstruction"),
                DeclarationHandle.Create(Module + "reconstruct_iff"),
                H("Exact stochastic reconstruction at even length"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "Subtract the laws of the two logical X eigenstates. When their signed contrast is nonzero, "
                    + "the difference forces both stochastic rows to be uniform on their own parity classes. "
                    + "Averaging the laws then makes the baseline constant within each class. Flipping two "
                    + "physical signs preserves the class and can reverse any prescribed two-site sign product. "
                    + "Its expectation therefore vanishes, and independence identifies the expectation with "
                    + "the product of the corresponding cosines. A single nonzero cosine cancels between "
                    + "complementary words. When interference vanishes, both rows can return the common law."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repetition-parity-two-sites"),
                DeclarationHandle.Create(Module + "reconstruct_length_two"),
                H("The two-site syndrome"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(Paragraph(Text(
                    "The only adjacent check equals the parity readout. Its two classes are singletons, "
                    + "so the kernel returning the unique syndrome in the observed class works at every angle."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repetition-parity-sharp-recovery-budget"),
                DeclarationHandle.Create(Module + "parityRecoveryBudget_iff"),
                H("Sharp worst-state error from one parity bit"),
                StatementSource.WithoutFormula(),
                CoherentNoise(),
                Blocks(
                    Paragraph(Text(
                        "For a given even-length angle tuple, a single stochastic decoder must "
                        + "serve all positive semidefinite trace-one logical inputs. The Born law "
                        + "depends affinely on the logical X coordinate, whose two extreme values "
                        + "are attained by physical inputs. Convexity of total variation therefore "
                        + "reduces the common budget to the two endpoint laws.")),
                    Paragraph(Text(
                        "At zero contrast the outcomes have a common law and a constant decoder "
                        + "returns it exactly. Otherwise the optimum is the parity-mass shift times "
                        + "the larger of the two conditional baseline distances from class uniformity. "
                        + "The finite binary recovery theorem supplies both the lower bound and "
                        + "one decoder attaining it."))),
                DescribeRole.Theorem))));
}
