using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class SeparatedTripleRecoveryDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/SeparatedTripleRecovery";
    private const string Digest =
        "Disjoint triples in a prescribed carrier realize a proper-time recovery lower bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Recovery lower bounds from disjoint triples"),
        Blocks(
            Describe.Lean(DescribeId.Create("separated-triple-recovery-pair"),
                DeclarationHandle.Create(Gid + ".exists_recovery_pair_of_separated_triples"),
                H("Two laws on the prescribed carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On [a,b] with a > 0 let the prescribed carrier contain a base point "
                        + "and finitely many triples. In cell i the two half lengths are at least "
                        + "d_i/8 for d_i > 0, and the whole length is at most d_i. The cells "
                        + "include their left endpoint and exclude their right endpoint and "
                        + "are pairwise disjoint. Assign nonnegative masses m_i summing to at most one. "
                        + "Require m_i d_i/a ≤ ε for each cell and ε ≥ 0.")),
                    Paragraph(Text(
                        "Let the moment readout at all three points of cell i be at most c_i. "
                        + "Its value at the base point must be nonnegative. The base value plus "
                        + "the sum of m_i c_i is at most M. A real weight is integrable on each "
                        + "cell and bounded below there by a nonnegative j_i.")),
                    Paragraph(Text(
                        "There are two probability laws carried by the prescribed set on which "
                        + "the moment readout is integrable and its integral is at most M. "
                        + "Their survival curves differ by at most ε at every threshold. "
                        + "The weighted absolute difference of the ordinary tails is integrable "
                        + "on [a,b], and its integral is at least the sum of m_i j_i a d_i/(32 b).")),
                    Paragraph(Text(
                        "The two endpoint atoms match the middle atom in inverse-weighted mass "
                        + "and first moment. This keeps each survival discrepancy within its own "
                        + "cell. The weighted tail integrals add over the disjoint cells. Both laws "
                        + "put their unused mass at the base point."))),
                DescribeRole.Theorem))));
}
