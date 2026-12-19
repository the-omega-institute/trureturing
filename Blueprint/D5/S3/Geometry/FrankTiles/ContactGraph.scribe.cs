using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class ContactGraphDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/ContactGraph";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The folded integer contact graph, edge-count identities, and surviving word counts.",
        H("Reverse survival and the forward contact matrix"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("size"),
                DeclarationHandle.Create(Module + ".size"),
                H("Folded core size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The state count is floor(M/2) for M = 3k+1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("state"),
                DeclarationHandle.Create(Module + ".State"),
                H("Positive overlap heights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("State k is Fin of the folded core size. The code i represents the integer displacement i+1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("height"),
                DeclarationHandle.Create(Module + ".height"),
                H("State height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The positive height of a state code i is its natural value plus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("displacement"),
                DeclarationHandle.Create(Module + ".displacement"),
                H("Positive signed representative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The representative displacement is the height of the state, cast to the integers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transition"),
                DeclarationHandle.Create(Module + ".transition"),
                H("Reverse count matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The row for a positive displacement and column for a positive target height counts input codes whose reverse update has that absolute displacement. A transition to zero contributes no entry."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("powers-count-endpoint"),
                DeclarationHandle.Create(Module + ".powers_count_endpoint"),
                H("Powers count surviving word endpoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The (i,j) entry of the nth power of the reverse matrix is the number of length-n input words from displacement i+1 with terminal absolute displacement j+1. Sign swapping preserves multiplicities and the core range is invariant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("power-row-sum-surviving"),
                DeclarationHandle.Create(Module + ".power_row_sum_surviving"),
                H("Row sums count survival"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Summing the endpoint counts over positive heights counts exactly the words that have not reached zero at length n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("transition-row-sum-le-three"),
                DeclarationHandle.Create(Module + ".transition_row_sum_le_three"),
                H("One-step substochastic count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every reverse row has sum at most three because only three input codes are available."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("power-row-sum-lower"),
                DeclarationHandle.Create(Module + ".power_row_sum_lower"),
                H("Uniform survival in matrix powers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive n with 3^n ≤ M, every row sum of the nth reverse count-matrix power is at least 2·3^(n-1), using survivingInputs_card_ge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact"),
                DeclarationHandle.Create(Module + ".contact"),
                H("The forward overlap contact count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The row of current height i and column of target height j counts ordered pairs of actual digits with |3i+a-b| = j. This is the entry convention of equation (6) after swapping signs and digit order. The positive heights range from 1 through floor(M/2)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("forward-displacement"),
                DeclarationHandle.Create(Module + ".forwardDisplacement"),
                H("Signed geometric recurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For signed displacement s and digit codes d,e the integer next state is 3s + digitValue(k,d) - digitValue(k,e). In a geometric path for x and x-s, d labels the latter and e labels the former."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("contact-apply-forward"),
                DeclarationHandle.Create(Module + ".contact_apply_forward"),
                H("Exact pair count of the source graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Each contact entry counts the ordered pairs whose forward displacement has the target absolute height. This is the paper’s equation (6), using the absolute value to fold signs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("transition-eq-contact-transpose"),
                DeclarationHandle.Create(Module + ".transition_eq_contact_transpose"),
                H("Exact transposition of the two graphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The unnormalized reverse count matrix is exactly the transpose of the forward contact matrix. Split by the two signs of the reverse target, use the unique matched digit, and swap ordered labels on the negative sign. No path multiplicity is lost."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-power-column-sum-surviving"),
                DeclarationHandle.Create(Module + ".contact_power_column_sum_surviving"),
                H("Survival in the paper’s orientation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The column sums of the powers of the forward contact matrix count surviving reverse input words from the corresponding positive height. Dividing the reverse matrix by three makes the row sums survival probabilities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("size-pos"),
                DeclarationHandle.Create(Module + ".size_pos"),
                H("Nonempty positive-order core"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The folded core has positive size for every positive k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-length"),
                DeclarationHandle.Create(Module + ".blockLength"),
                H("Logarithmic block length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The block length is the base-three logarithm of 3k+1 rounded down. It is the largest n satisfying 3^n ≤ M."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("block-length-pos"),
                DeclarationHandle.Create(Module + ".blockLength_pos"),
                H("Positive admissible length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive k the selected block length is positive."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-length-admissible"),
                DeclarationHandle.Create(Module + ".blockLength_admissible"),
                H("Admissible base power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k, three to the selected block length is at most M."))),
                DescribeRole.Theorem))));
}
