using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationLogWeightDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/perkovicplacke2026linearconstraints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fractal generator admits an excitation family whose log flipped-bit weight has order r.",
        H("Exponential flipped-bit growth in Remark 2.11"),
        Blocks(
            Paragraph(Text("Perković and Placke, arXiv:2612.00406v1, Remark 2.11, write ‘Numerically, we observe that there always exists a choice of excitation for which the number of flipped bits in Eᵣ grows exponentially with r.’")),
            Describe.Lean(
                DescribeId.Create("log-weight-per-witness"),
                DeclarationHandle.Create(Owner + "log_weight_isTheta_of_witness"),
                H("The constructed family for each witness grows exponentially"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a fixed witness the eventual lower bound is 2ʳ/(4a) and the upper bound is wt(p)tʳ with t ≥ 2. Taking logs and absorbing the fixed additive terms gives positive lower and upper linear bounds in r."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remark-2-11"),
                DeclarationHandle.Create(Owner + "remark_2_11_log_weight"),
                H("Every fractal generator admits the claimed excitation"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Choose p and e from Definition 2.4 and use the Appendix C family Eᵣ = f^(2ʳ−1) • p. The result includes the complete Laurent-polynomial syndrome identity at every r and the asymptotic statement about labelled flip counts."))),
                DescribeRole.Theorem))));
}
