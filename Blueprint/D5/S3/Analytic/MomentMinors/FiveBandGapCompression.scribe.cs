using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class FiveBandGapCompressionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five-band probe positivity can be tested on lattice words without isolated unit gaps.",
        H("Gap compression for five-band probe positivity"),
        Blocks(
            Definition("successive-gap", "successiveGap", "Successive gap",
                "Read the difference to the next site, and take zero past the last site."),
            Definition("belongs-to-unit-pair", "belongsToUnitPair", "An adjacent pair of unit gaps",
                "The given gap and at least one existing neighbor are both one."),
            Describe.Lean(
                DescribeId.Create("all-probes-pos-semidef-iff-no-isolated-unit-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/FiveBandGapCompression."
                    + "all_probes_posSemidef_iff_no_isolated_unit_gap"),
                H("A reduced test for every probe count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive probe count n, a period L > 0, and a complex square-integrable "
                        + "generator of positive squared norm supported almost everywhere in an interval "
                        + "of width less than L. The central band is 1 and the first and second pairs of "
                        + "bands have real coefficients −x and −r with 0 ≤ x ≤ r. Positivity at "
                        + "all real n-probe tuples is equivalent to positivity at all increasing "
                        + "integer patterns starting at zero with gaps in {1,2} and every unit gap "
                        + "adjacent to another unit gap.")),
                    Paragraph(Text(
                        "Retain the members of every neighboring pair of unit gaps and replace the "
                        + "other gaps by two. Over one gap this can raise the weight from x to r or "
                        + "from zero to r. Over two gaps the only possible nonzero original entry "
                        + "comes from a pair of unit gaps, which is retained. Larger intervals "
                        + "contribute zero. The resulting matrix B subtracted from the identity "
                        + "dominates the original A entry by entry.")),
                    Paragraph(Text(
                        "Test the larger section on the vector of coordinate moduli of any complex "
                        + "test vector. The real part of the quadratic form for I−A is bounded "
                        + "below by the quadratic form for I−B on those moduli. This transfers positivity "
                        + "even at a singular section and gives the universal real-probe criterion "
                        + "by the bounded lattice equivalence."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string selector, string heading, string text) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Analytic/MomentMinors/FiveBandGapCompression." + selector),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);
}
