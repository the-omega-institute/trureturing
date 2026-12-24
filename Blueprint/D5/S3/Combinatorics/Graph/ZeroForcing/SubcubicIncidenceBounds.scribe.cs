using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicIncidenceBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/kishore2026zeroforcing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting two-edge overlaps bounds the number of successful triples.",
        H("Incidence lower bounds"),
        Blocks(
            Entry("eligible_lower_bound", "Eligible-pair incidence bound",
                "Let H be a finite simple subcubic graph of order n and fix one connected component C of H. Let q count eligible pairs in C, s count distinct pairs in productive triples of C, and t count productive triples in C. Let x count successful white triples in Hᶜ with at least two vertices in C. For n at least nine, (n−9)q + 4t ≤ x. The repository derives this eligible-graph bound by applying the incidence method of Kishore, §2, Lemma 4, to all eligible edges of C. Each eligible edge has at least n−4 successful extensions, and productive pairs give an extra 3t incidences in total. The eligible degree is at most six, so the sum of two-edge overlaps is at most 5q. The t productive triangles restore one term each in inclusion–exclusion."),
            Entry("productive_lower_bound", "Productive-pair incidence bound",
                "For a finite simple subcubic H of order n ≥ 5, take s, t, and x for one fixed connected component as above. The component adaptation of Kishore, §2, Lemma 4(2), gives (n−12)s + 13t ≤ x + (12−n)s with natural subtraction. At a vertex the number r of productive triples is at most three, and its productive degree d satisfies r ≤ d ≤ 2r. The number of two-edge overlaps there is at most 4d−3r, giving a total of at most 8s−9t. The component form of Lemma 4(1) supplies the extra 3t incidences, and the t productive triangles restore one term each in inclusion–exclusion."))));

    private static DocumentBlock Entry(string selector, string title, string body) =>
        Describe.Lean(
            DescribeId.Create(selector.Replace('_', '-')),
            DeclarationHandle.Create(Owner + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(body))),
            DescribeRole.Theorem);
}
