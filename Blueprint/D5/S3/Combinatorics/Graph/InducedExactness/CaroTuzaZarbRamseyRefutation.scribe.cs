using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness;

internal sealed class CaroTuzaZarbRamseyRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four-vertex matching is exact for the single-edge triple, which has Ramsey-good order three.",
        H("Caro–Tuza–Zarb Open Problem 2 is false"),
        Blocks(
            Definition("exact", "Exact hosts", "Exact",
                "For H on Fin k and G on Fin m, require k ≤ m. For every vertex embedding e from Fin k "
                + "into Fin m, the induced pullback G.comap e must be isomorphic to H or incomparable "
                + "with H in both directions. The incomparability branch requires both ¬ (H ⊑ G.comap e) "
                + "and ¬ (G.comap e ⊑ H). Mathlib's ordinary containment ⊑ asks for an injective "
                + "edge-preserving map and allows extra edges in the target. Both graphs in these "
                + "containment tests have order k, so the injections are bijections and test the spanning "
                + "containment of Section 1."),
            Definition("ramsey-good", "Ramsey-good orders", "RamseyGood",
                "An order r is Ramsey-good for H if every simple graph G on Fin r satisfies H ⊑ G "
                + "or Kₖ ⊑ Gᶜ, where Kₖ is the complete graph on Fin k. Both alternatives use ordinary "
                + "containment. Goodness is upward closed because a graph of larger order can be "
                + "restricted to r vertices and either copy in the restriction embeds into the "
                + "corresponding graph on the full vertex set."),
            Definition("claim", "The printed universal bound", "claim",
                "Open Problem 2 in Section 7 of arXiv:2605.22077v2 asks whether f(H) ≤ R(H, Kₖ) "
                + "for every simple k-vertex H with k ≥ 3, H ≠ ⊤ and H ≠ ⊥. The closed proposition "
                + "requires m ≤ r for every Ramsey-good order r and every exact host G on Fin m. "
                + "Finite Ramsey theory gives a least good order R(H, Kₖ). A bound for every good "
                + "order applies at that least order, and m ≤ R(H, Kₖ) implies m ≤ r for every good "
                + "r by minimality. Since f(H) is the maximum exact host order for these patterns "
                + "by Theorem 4.2, bounding each host at the least good order is equivalent to the printed bound."),
            Describe.Lean(
                DescribeId.Create("caro-tuza-zarb-ramsey-result"), DeclarationHandle.Create(Prefix + "result"),
                H("The four-vertex matching refutes the bound"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take H = K₂ ⊔ K₁ on Fin 3 with sole edge {0,1}, and M = 2K₂ on Fin 4 "
                        + "with edges {0,1} and {2,3}. The edge {0,1} and missing edge {0,2} give the "
                        + "edgeless and complete exclusions, respectively. Deleting one vertex of M "
                        + "leaves one matching edge and an isolated vertex, so every induced triple "
                        + "satisfies the isomorphism branch of Exact. The host has order 4 ≥ 3. "
                        + "The authors already give f(H) = 4 in Section 2, Observation 7.")),
                    Paragraph(Text(
                        "Every graph on Fin 3 that has an edge contains an ordinary copy of H. Map "
                        + "the endpoints of H's sole edge to that edge and send the remaining vertex "
                        + "to the third vertex. An edgeless graph has complete complement. Thus order "
                        + "three is Ramsey-good, and every smaller order fails because either copy "
                        + "requires three vertices. Hence R(H, K₃) = 3.")),
                    Paragraph(Text(
                        "Applying claim at k = r = 3, m = 4 and G = M yields 4 ≤ 3. The literal "
                        + "Lean conclusion ¬ claim refutes the entire printed universal assertion."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("caro-tuza-zarb-2026-question-two"), ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(
            DescribeId.Create("caro-tuza-zarb-ramsey-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
