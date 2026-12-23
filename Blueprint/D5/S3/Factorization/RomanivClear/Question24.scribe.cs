using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.RomanivClear;

internal sealed class RomanivQuestion24Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Factorization/RomanivClear/Question24.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/romaniv2026clearrings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A countable 2-good domain has Bass stable range one and fails unit-regular stable range one.",
        H("Romaniv's Question 2.4"),
        Blocks(
            Describe.Lean(DescribeId.Create("romaniv-q24-two-good"),
                DeclarationHandle.Create(Prefix + "TwoGood"),
                H("2-goodness"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every element is a sum of two units, as in Section 1, p. 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-stable-range"),
                DeclarationHandle.Create(Prefix + "StableRangeOne"),
                H("Bass stable range one"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every comaximal pair c, d, some t in the ring makes c + dt a unit. In a commutative ring the Mathlib predicate IsCoprime gives exactly a Bézout certificate, equivalently cR + dR = R."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-unit-regular"),
                DeclarationHandle.Create(Prefix + "UnitRegular"),
                H("Unit-regular elements"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An element x is unit-regular if x = xvx for some unit v, as in Section 1, p. 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-clear"),
                DeclarationHandle.Create(Prefix + "Clear"),
                H("Clear rings"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every element is a sum of a unit-regular element and a unit, as in Section 1, p. 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-ursr"),
                DeclarationHandle.Create(Prefix + "UnitRegularStableRangeOne"),
                H("Unit-regular stable range one"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The multiplier in the comaximal-pair formulation of stable range one must be unit-regular. The commutative multiplication makes the two orientations in Section 2, p. 3, equivalent."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed implication"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Question 2.4, p. 5, asks if every nonzero commutative clear ring of stable range one has unit-regular stable range one. The claim quantifies over unital commutative rings with carriers in Type 0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-witness-type"),
                DeclarationHandle.Create(Prefix + "Counterexample"),
                H("Counterexample data"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The data comprise a countable commutative domain with 2-goodness and stable range one, and a comaximal pair of nonunits a, b such that a + bu is a nonunit for every unit u."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-witness"),
                DeclarationHandle.Create(Prefix + "counterexample"),
                H("The countable limit domain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Start with the rational polynomial ring and mark X and X² + 1. Their Bézout relation is (−X)X + (X² + 1) = 1. Polynomial units are constants. The coefficient of X² excludes a unit multiplier.")),
                    Paragraph(Text("At each stage, service one task by localizing a polynomial extension. For a comaximal pair c, d with d nonzero, invert the primitive linear polynomial c + dT, which is irreducible and hence prime over the stage UFD. If d = 0, the multiplier zero suffices. For an element c, invert the monic polynomial T(T − c). The resulting units T and −(T − c) sum to c. Both operations preserve the marked obstruction.")),
                    Paragraph(Text("Every stage is a countable UFD. The natural-number pairing enumerates the rows of transported tasks, and each task from each stage reaches a prescribed later stage. The injective direct limit is a countable domain. Each limit element has a stage representative. A limit Bézout relation or inverse equation descends to a common stage by gathering its finitely many entries and applying injectivity. Thus the two-unit and stable-range-one properties hold throughout the limit, and the marked obstruction persists."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A negative answer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every unit is unit-regular using its inverse, so 2-goodness implies clearness. In a domain a nonzero unit-regular element is a unit by cancellation in x = xvx.")),
                    Paragraph(Text("For the marked comaximal pair, the multiplier zero gives the nonunit a. A unit multiplier gives a nonunit by the obstruction. The explicit countable domain therefore refutes the proposed implication."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("romaniv-2026-clear-stable-range-one"),
                    ResolutionKind.Refuted)))));
}
