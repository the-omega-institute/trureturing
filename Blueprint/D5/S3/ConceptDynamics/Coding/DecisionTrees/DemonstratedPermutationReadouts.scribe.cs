using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class DemonstratedPermutationReadoutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compatibility and finite image cardinality for four observations of two permutations subject to a demonstrated composition.",
        H("Four Observations of Two Permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-permutation-observations"),
                DeclarationHandle.Create(Owner + "readings"), H("Four observations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the query input, record each permutation's value followed by both orders of composition."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("compatible-permutation-observations"),
                DeclarationHandle.Create(Owner + "Compatible"), H("Compatibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two compositions give distinct values. In each table, the two prescribed rows name equal inputs exactly when they prescribe equal outputs."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("prescribed-demonstration-answer"),
                DeclarationHandle.Create(Owner + "fixed_readings_iff"), H("Prescribed demonstration answer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The carrier has at least five labels. The demonstration and query inputs differ, and the four composition endpoints must be pairwise distinct. The prescribed answer must occur at one of the demonstration endpoints. Realizability holds exactly when the four query observations are compatible, the prescribed answer differs from both query endpoints, and the following obstruction is absent. The answer, demonstration input and two first values coincide, while both query endpoints differ from the query input.")),
                    Paragraph(Text("Construct two partial tables by choosing the intermediate and final values at the demonstration input. Keep equality of row addresses equivalent to equality of assigned values in each table. Pinned Mathlib's extension theorem turns each finite compatible table into a permutation.")),
                    Paragraph(Text("The distinct-input hypothesis prevents repeated endpoints. On a four-label carrier with distinct labels x,d,u,v, prescribe both first values to be d and the two query endpoints to be u,v. At d, each composition would have to avoid u,v by admissibility and avoid d by injectivity. Both would then have to equal x."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("variable-demonstration-answer"),
                DeclarationHandle.Create(Owner + "variable_answer_readings_iff"), H("Variable demonstration answer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the same size and distinct-input hypotheses, allowing the answer to vary leaves exactly the compatibility conditions. One may choose an answer outside the two query endpoints and the demonstration input."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("permutation-observations-image"),
                DeclarationHandle.Create(Owner + "image"), H("Finite observation image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Collect distinct quadruples over the pairs of permutations admissible for at least one demonstration answer."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("permutation-observations-cardinality"),
                DeclarationHandle.Create(Owner + "card_image"), H("Cardinality of the observation image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For distinct demonstration and query inputs on a carrier of size n at least five, the image has (n − 1)(n − 2)(n² − 2n + 4) elements.")),
                    Paragraph(Text("Count compatible endpoint pairs for each pair of first observations. When both first observations equal the query input there are no choices. When exactly one equals it, one composition endpoint is forced and the other excludes two labels. When neither equals it, exclude one label in each endpoint coordinate and remove pairs with equal endpoints before summing."))),
                DescribeRole.Theorem))));
}
