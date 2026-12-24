using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class RelativeTripleRecoveryDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/RelativeTripleRecovery";
    private const string Digest =
        "Separated triples give recovery lower bounds within relative measure bounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Recovery lower bounds around a fixed probability"),
        Blocks(
            Describe.Lean(DescribeId.Create("relative-triple-recovery-pair"),
                DeclarationHandle.Create(Gid + ".exists_relative_recovery_pair_of_separated_triples"),
                H("Two perturbed laws with fixed relative bounds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let Q be a probability on [a,b], with a > 0, and let η lie in [0,1]. "
                        + "Use finitely many triples u_i < v_i < w_i with disjoint cells [u_i,w_i). "
                        + "For each i the two adjacent gaps are at least d_i/8, with d_i > 0, "
                        + "and the total span is at most d_i. Choose nonnegative masses m_i.")),
                    Paragraph(Text(
                        "The endpoint law in a cell assigns weights u_i(w_i−v_i)/(v_i(w_i−u_i)) "
                        + "and w_i(v_i−u_i)/(v_i(w_i−u_i)). Let P be the sum of these endpoint laws "
                        + "with masses m_i, and N the sum of the middle atoms with the same masses. "
                        + "Assume P + N ≤ η Q. Require 2 m_i(w_i−v_i)(v_i−u_i)/(v_i(w_i−u_i)) ≤ ε "
                        + "for every cell, with ε ≥ 0.")),
                    Paragraph(Text(
                        "Let the weight be integrable in each cell and bounded below there by j_i ≥ 0. "
                        + "There are two probabilities between (1−η)Q and (1+η)Q whose first-transition "
                        + "survival functions differ by at most ε at every threshold. The weighted "
                        + "absolute strict-tail difference is integrable on [a,b]. Its integral is at "
                        + "least 2 times the sum of m_i j_i a d_i/(32 b).")),
                    Paragraph(Text(
                        "Remove P + N from Q and add 2P to the common residual in one law and 2N "
                        + "in the other. The two added measures have equal mass. The residual "
                        + "cancels from both readout differences, and the cell estimates apply to "
                        + "twice the localized difference."))),
                DescribeRole.Theorem))));
}
