using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.PriceRecord;

internal sealed class CanonicalRecordHarmonicDefectDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Robin/PriceRecord/CanonicalRecordHarmonicDefect";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At real references X ≥ max(exp(4), 729), a weighted harmonic sum controls the higher "
        + "inventory of the deterministic strict record and sharpens its complete defect bound.",
        H("Canonical record harmonic defect"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("harmonic-higher-mass-response"),
                DeclarationHandle.Create(Gid + ".harmonic_higher_mass_response"),
                H("Higher mass across the relative price bracket"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be real with max(exp(4), 729) ≤ X. Put L = log X, "
                        + "q = referencePrice(X) = 1/(X log X), s = 3/X, "
                        + "η₋ = (1 − s)q and η₊ = (1 + s)q. The difference "
                        + "higherMass(strictInteger(η₋)) − higherMass(strictInteger(η₊)) lies "
                        + "between 0 and L(6 log 2 + 1 + log(6L)), inclusive. Here higherMass "
                        + "sums log p over the pairs (p, j) with p prime and 2 ≤ j ≤ the exponent "
                        + "of p in the integer.")),
                    Paragraph(Text(
                        "The prices are positive and ordered, so the strict higher inventories "
                        + "are nested and their mass difference is the sum of log p over the extra "
                        + "coordinates at η₋. Every such term is nonnegative. In layer j, strict "
                        + "occupancy at both prices places each extra prime in [aⱼ, bⱼ), where "
                        + "aⱼ = cutoff(j, η₊) and bⱼ = cutoff(j, η₋) are the clamped cutoffs. "
                        + "A layer with an extra coordinate has bⱼ > 2. The active-root bounds give "
                        + "bⱼ ≤ 2 X^(1/j) and j < 6L, with j interpreted in ℝ in these bounds.")),
                    Paragraph(Text(
                        "Since j ≥ 2, cutoff movement gives bⱼ − aⱼ ≤ 9s bⱼ/j ≤ 27/√X ≤ 1. "
                        + "At X = 729, the bound 27/√X equals one. Two distinct natural points "
                        + "would differ by at least one, whereas any two points in this half-open "
                        + "interval differ by less than one. Thus the projection of the extra "
                        + "coordinates to their layer index is injective.")),
                    Paragraph(Text(
                        "For each extra coordinate, p < bⱼ ≤ 2 X^(1/j) bounds log p by "
                        + "log 2 + L/j. Enlarge the sum of these nonnegative weights to all "
                        + "natural indices 1 ≤ j ≤ n, where n = ⌊6L⌋. The resulting sum is "
                        + "n log 2 + L ∑ⱼ₌₁ⁿ 1/j. The floor gives n ≤ 6L and Mathlib's "
                        + "harmonic_floor_le_one_add_log gives ∑ⱼ₌₁ⁿ 1/j ≤ 1 + log(6L), "
                        + "using 1 ≤ 6L from log X ≥ 4. This yields the asserted mass bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("deterministic-harmonic-inventory-bound"),
                DeclarationHandle.Create(Gid + ".deterministic_harmonic_inventory_bound"),
                H("Higher inventory of the deterministic optimizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be real with max(exp(4), 729) ≤ X, set q = referencePrice(X), "
                        + "μ = firstLayerPrice(X + 1) and m = strictInteger(μ), and put "
                        + "M = higherMass(m) − higherMass(strictInteger(q)). Then "
                        + "0 ≤ M ≤ (log X)(6 log 2 + 1 + log(6 log X)).")),
                    Paragraph(Text(
                        "The canonical power-defect theorem gives (1 − 3/X)q ≤ μ < q, "
                        + "and q ≤ (1 + 3/X)q. At these positive prices the higher "
                        + "inventories decrease by inclusion as the price increases. The extra "
                        + "coordinates at μ relative to q are therefore a subset of those at "
                        + "(1 − 3/X)q relative to (1 + 3/X)q. Since each log p is nonnegative, "
                        + "M is nonnegative and bounded by the mass response across the full bracket."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("canonical-record-higher-loss-bound"),
                DeclarationHandle.Create(Gid + ".canonical_record_higher_loss_bound"),
                H("Harmonic bound for the loss from layer two onward"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be real with max(exp(4), 729) ≤ X and let "
                        + "m = strictInteger(firstLayerPrice(X + 1)). For "
                        + "H = completeSecondLayerLoss(X, m) + completeHigherLayerLoss(X, m), "
                        + "one has 0 ≤ H ≤ 3(6 log 2 + 1 + log(6 log X))/X².")),
                    Paragraph(Text(
                        "Put μ = firstLayerPrice(X + 1) and q = referencePrice(X). The higher "
                        + "inventory at q is contained in the higher inventory at μ. The complete "
                        + "higher-loss identity sums layerLoss over their union. Every common "
                        + "coordinate is occupied in m and has positive margin at q, so its loss "
                        + "is zero. For each extra coordinate (p, j) of m, the marginal "
                        + "g = goldenLayerMarginal(p, j) lies in (μ, q] and the loss is "
                        + "(q − g) log p, which is zero at g = q.")),
                    Paragraph(Text(
                        "For M = higherMass(m) − higherMass(strictInteger(q)), the sum of log p "
                        + "over the extra coordinates is exactly M. Summing their nonnegative "
                        + "losses gives 0 ≤ H ≤ (q − μ)M. The lower price bracket bounds "
                        + "q − μ by (3/X)q. Using the harmonic inventory bound and "
                        + "q = 1/(X log X), the factor log X cancels, leaving the displayed bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("canonical-record-harmonic-defect"),
                DeclarationHandle.Create(Gid + ".canonical_record_harmonic_defect"),
                H("Higher loss and complete defect at a real reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be real with max(exp(4), 729) ≤ X, let "
                        + "μ = firstLayerPrice(X + 1) = log(1 + 1/(X + 1))/log(X + 1), "
                        + "and let m = strictInteger(μ) be the strict optimizer at μ. "
                        + "Write D = actualDefect(X, m), the "
                        + "unrestricted optimum at q = referencePrice(X) = 1/(X log X) minus "
                        + "the objective of m at q. Set R = D − completeFirstLayerLoss(X, m) "
                        + "and B = 6 log 2 + 1 + log(6 log X). Then 0 ≤ R ≤ 3B/X² and "
                        + "0 ≤ D ≤ (3B + 7/4)/X².")),
                    Paragraph(Text(
                        "The exact loss decomposition identifies R with "
                        + "completeSecondLayerLoss(X, m) + completeHigherLayerLoss(X, m). "
                        + "It is a sum of nonnegative losses over the higher coordinates of m "
                        + "outside the reference inventory. Each such loss is at most "
                        + "(q − μ) log p. The price bracket controls their "
                        + "mass by widening from the prices μ and q to (1 − 3/X)q and "
                        + "(1 + 3/X)q. In an active layer the lower-price cutoff is at most "
                        + "2 X^(1/j), and cutoff movement bounds the half-open interval's width "
                        + "by 27/√X ≤ 1. At most one prime per layer contributes, with weight "
                        + "at most log 2 + (log X)/j and j < 6 log X. The harmonic sum bounds "
                        + "the extra mass by (log X)B. Multiplying by the gap bound "
                        + "q − μ ≤ (3/X)q gives R ≤ 3B/X².")),
                    Paragraph(Text(
                        "The theorem canonical_record_power_defect supplies 0 ≤ D and "
                        + "completeFirstLayerLoss(X, m) ≤ (7/4)/X² for the same optimizer. "
                        + "Adding this first-layer bound to the bound for R gives the stated "
                        + "complete defect bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("canonical-record-higher-loss-is-little-o"),
                DeclarationHandle.Create(Gid + ".canonical_record_higher_loss_isLittleO"),
                H("Higher loss is little-o of log X over X squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real X set m(X) = strictInteger(firstLayerPrice(X + 1)) and "
                        + "H(X) = completeSecondLayerLoss(X, m(X)) + completeHigherLayerLoss(X, m(X)). "
                        + "For every ε > 0 there is a real T such that every real X ≥ T "
                        + "satisfies |H(X)| ≤ ε |(log X)/X²|.")),
                    Paragraph(Text(
                        "Eventually X ≥ max(exp(4), 729), so the positive comparison function "
                        + "(log X)/X² normalizes the harmonic upper bound for H(X) to "
                        + "(3(6 log 2 + 1 + log 6) + 3 log log X)/log X. The constant divided "
                        + "by log X tends to zero, and log log X/log X tends to zero by composing "
                        + "the limit log t/t → 0 with t = log X → +∞. The nonnegative loss "
                        + "ratio is squeezed to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("canonical-record-defect-is-little-o"),
                DeclarationHandle.Create(Gid + ".canonical_record_defect_isLittleO"),
                H("Complete defect is little-o of log X over X squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real X set D(X) = actualDefect(X, strictInteger(firstLayerPrice(X + 1))). "
                        + "For every ε > 0 there is a real T such that every real X ≥ T "
                        + "satisfies |D(X)| ≤ ε |(log X)/X²|.")),
                    Paragraph(Text(
                        "Eventually X ≥ max(exp(4), 729). Dividing the complete defect bound "
                        + "by (log X)/X² gives the nonnegative ratio an upper bound of "
                        + "(3(6 log 2 + 1 + log 6) + 7/4 + 3 log log X)/log X. The first-layer "
                        + "allowance contributes (7/4)/log X to this upper bound. It tends to "
                        + "zero together with the other constant term and the log log term, "
                        + "so the complete defect ratio tends to zero."))),
                DescribeRole.Theorem))));
}
