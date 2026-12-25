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
                    Paragraph(Text("Write a=A(x), b=B(x), u=B(a), and v=A(b). At the demonstration input write m=A(d), n=B(d), p=B(m), and q=A(n). In each partial table, row addresses must agree exactly when their assigned values agree. These tests determine which choices are available for m,n,p,q.")),
                    Paragraph(Text("When d=b and d differs from a, the first table forces m=v. If v=x, then p=b, and if v=b, then p=n. The available endpoint and intermediate labels supply the remaining choices, with the answer prescribed at whichever endpoint can take it. When d=a and d differs from b, exchange the two tables. When d=a=b, both intermediate values are forced. If v=x then p=d, and if u=x then q=d. If neither equality holds, injectivity excludes d at both endpoints. Every other permitted answer can be assigned to one endpoint, leaving at most four excluded labels for the other.")),
                    Paragraph(Text("When d differs from both a and b, orient the two orders so e can serve as the first endpoint. This rules out a forced-address conflict when e=b and v=x, and the simultaneous exclusion of both x and d by u and e. Choose m outside the already used first-table images and d, with m=x exactly when e=b. Seek a new n outside the known row and endpoint exclusions, and a new q outside the occupied images and other endpoints. If the set excluded for q exhausts five labels, reuse the x or d row of A when its image meets the endpoint constraints. If the set excluded for n exhausts the carrier, the visible labels exhaust it as well. The assignments then split according to a=b, or to v=b when a differs from b. In the latter case the available labels force a=u or a=e. The case a=e uses a further order swap. These cases give compatible partial tables. Pinned Mathlib's extension theorem completes each table to a permutation.")),
                    Paragraph(Text("Coincident inputs force repetition within both orders. Admissibility requires all four endpoints to be pairwise distinct. On a four-label carrier with distinct labels x,d,u,v, prescribe both first values to be d and the two query endpoints to be u,v. At d, each composition would have to avoid u,v by admissibility and avoid d by injectivity. Both would then have to equal x."))),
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
                    Paragraph(Text("Count compatible endpoint pairs for each ordered pair of first observations. When both equal the query input there are no endpoint choices. There are 2(n − 1) first pairs with exactly one entry equal to the query input. Each forces one endpoint and admits n − 2 choices for the other.")),
                    Paragraph(Text("For first pairs with neither entry equal to the query input, the endpoint rectangle has (n − 1)² elements. Equal first entries give n − 1 such first pairs, each with n − 1 diagonal endpoints to remove. Distinct first entries give (n − 1)(n − 2) first pairs, each with n − 2 diagonal endpoints to remove. Summing the three contributions gives the displayed cardinality."))),
                DescribeRole.Theorem))));
}
