using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.Dedekind;

internal sealed class RomanivSectionSixTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/romaniv2026clearrings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Clearness of the full two-by-two matrix ring over a domain of finite character implies 2-goodness.",
        H("Romaniv’s Dedekind-domain question"),
        Blocks(
            Describe.Lean(DescribeId.Create("romaniv-six-two-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed Dedekind domain"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Romaniv v1, §6(2), printed p. 13, asks whether a Dedekind domain with nontrivial ideal class group can have a clear two-by-two matrix ring that fails to be 2-good. The claim quantifies over carriers in Type 0, their ring structures and the Dedekind property. The finite-character theorem is universe-polymorphic. Nontriviality refers to the group of invertible fractional ideals modulo principal ideals. The ring properties quantify over the entire matrix ring. Section 1, p. 1, defines clearness using one unit and one unit-regular element, and 2-goodness using two units."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-finite-character"),
                DeclarationHandle.Create(Prefix + "twoGoodRing_of_clearRing_of_finiteCharacter"),
                H("The finite-character implication"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let R be a commutative integral domain in which every nonzero scalar belongs to finitely many maximal ideals. If every two-by-two matrix over R is clear, then for each matrix A there are matrices X and Y with A = X + Y and both determinants units in R. The determinant criterion makes X and Y matrix units.")),
                    Paragraph(Text("Normalize a clear decomposition by its unit summand when the unit-regular summand has zero determinant. For the normalized matrix N with nonzero determinant, finite Chinese remaindering gives a column of N applied to a vector (1, x) whose entries generate R. A determinant-one change of bases gives an explicit split.")),
                    Paragraph(Text("If N has zero determinant and trace one, a scalar unit distinct from one gives a determinant split using a commutator and Chinese remaindering. When one is the sole scalar unit, a nonfield requires a new clear decomposition of tN for a nonzero nonunit t. The affine determinant identity in t yields the desired split. The field case uses a unimodular column."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("romaniv-six-two-result"), DeclarationHandle.Create(Prefix + "result"),
                H("No such Dedekind domain exists"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Dedekind ideal factorization gives finite character. Applying the finite-character implication to the ring in the proposed example contradicts its failure of 2-goodness. The implication applies to every ideal class group, of any cardinality.")),
                    Paragraph(Text("Romaniv’s Theorem 3.2 is an elementwise equivalence under a similarity hypothesis on nontrivial idempotents. The finite-character result uses clearness of the whole matrix ring and has no similarity hypothesis."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("romaniv-2026-clear-dedekind-matrix-ring"),
                    ResolutionKind.Refuted)))));
}
