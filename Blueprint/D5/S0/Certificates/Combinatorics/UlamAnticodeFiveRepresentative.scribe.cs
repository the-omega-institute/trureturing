using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveRepresentativeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveRepresentative.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three representatives are admissible families of size eighteen in distinct orbits, and each encoded target is an image of a representative.",
        H("Three separated representatives and target transport"),
        Blocks(
            Paragraph(Text(
                "The family UlamAnticodeFiveCertificate.representative i consists of the "
                + "permutations whose word codes occur in UlamAnticodeFiveCertificate.repCodes i. "
                + "A word code records the five symbols in order as decimal digits one through five, "
                + "adding one to each symbol. Reading the digits and subtracting one recovers every "
                + "position of the permutation, so the code determines it uniquely.")),
            Describe.Lean(DescribeId.Create("representative-witness"),
                DeclarationHandle.Create(Prefix + "representative_witness"),
                H("Each representative is an admissible eighteen-member family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative.representative_witness "
                        + "takes UlamAnticodeFiveCertificate.WordBinding and proves that for each i in Fin 3, "
                        + "representative i has cardinality eighteen and satisfies UlamAnticodeFiveCertificate.Admissible. "
                        + "Every pair of distinct members shares an ordered subsequence of length three. "
                        + "For each ordered triple some member omits it, and for each permutation center "
                        + "some member shares no subsequence of length four with that center.")),
                    Paragraph(Text(
                        "Under the rank equivalence, the ranks whose codes are in repCodes i map exactly to "
                        + "representative i. The rank checks give the cardinality and pairwise condition. "
                        + "Rank zero belongs to each representative rank set, so a triple common to the "
                        + "whole family must occur in its word. The cylinder check excludes each such "
                        + "triple, and checking all center ranks excludes every radius-one ball."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("representative-separation"),
                DeclarationHandle.Create(Prefix + "representative_separation"),
                H("Distinct representatives remain distinct under the action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative.representative_separation "
                    + "has type UlamAnticodeFiveCertificate.WordBinding → "
                    + "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.RepresentativeSeparation. "
                    + "For every pair of indices i and j in Fin 3 with i < j, every label permutation, "
                    + "and either reversal flag, the image of representative i differs from representative j. "
                    + "The rank equivalence gives a rank for every label permutation. The check compares "
                    + "the resulting set of word codes against the codes of representative j. Equality "
                    + "of the families would force equality of these code sets."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("target-orbit-bridge"),
                DeclarationHandle.Create(Prefix + "target_orbit_bridge"),
                H("Every covered target transports back to a representative orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative.target_orbit_bridge "
                        + "has type UlamAnticodeFiveCertificate.WordBinding → "
                        + "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.TargetOrbitBridge. "
                        + "For any family F and label permutation, suppose the ranks of the relabelled "
                        + "words of F form an element of UlamAnticodeFiveCertificate.targets. Then some "
                        + "index i in Fin 3 satisfies UlamAnticodeFiveCertificate.SameOrbit F (representative i).")),
                    Paragraph(Text(
                        "A target records a representative index i, a label rank r and a reversal flag. "
                        + "For each representative word, the code calculation uses its decoded symbols "
                        + "as indices into vertexWord r and reverses the resulting list when the flag is true. "
                        + "Under the equivalence e, the entry of vertexWord r at a symbol x is e r applied "
                        + "to x. This identifies the target's codes with the codes of the acted family. "
                        + "Injectivity of the word code then identifies the relabelled family itself with "
                        + "that image of representative i. Undoing the original relabelling gives the orbit relation."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Target membership gives existence of a representative for the original family. "
                + "If two indices represented that family, composing their orbit relations would map "
                + "one representative to the other. Separation rules this out for distinct indices.")))));
}
