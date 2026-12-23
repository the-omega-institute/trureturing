using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class MitrovicConjectureFiveThreeRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/mitrovic2025linearfunctionposet");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two disjoint dual forks refute Mitrović’s automorphism formula for compatibility fibers.",
        H("A six-element counterexample to Mitrović’s Conjecture 5.3"),
        Blocks(
            Describe.Lean(DescribeId.Create("mitrovic-5-3-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Automorphisms and the least compatibility fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Relabel a finite poset by the positions from zero to one less than its size. A listing is a bijection from these positions to the elements. Each composition corresponds to its set of internal cuts between consecutive positions. It is compatible with a listing when each consecutive block is a linear extension of the subposet induced by the elements of that block.")),
                    Paragraph(Text(
                        "A compatibility fiber consists of all listings with the same family of compatible compositions. Conjecture 5.3 asserts that, for every finite poset, the number of order automorphisms equals the minimum of the sizes of these fibers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mitrovic-5-3-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Two dual forks give four automorphisms and a smallest fiber of eight"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the poset on the labels 0 through 5 with strict comparisons 0 < 4, 0 < 5, 1 < 3 and 2 < 3. One component has a unique minimum and the other a unique maximum. The four automorphisms independently swap the two leaves of each component.")),
                    Paragraph(Text(
                        "A block is a linear extension exactly when it contains no reversed comparison. Thus a cut set is compatible exactly when it separates the two positions of each reversed arrow. Over all cut sets, these tests give a Boolean list for each listing. Two listings have equal Boolean lists exactly when their compatible families agree.")),
                    Paragraph(Text(
                        "Enumerating the permutations and counting equal Boolean lists gives at least eight listings in every fiber. The listing (4, 1, 2, 3, 0, 5) has exactly eight in its fiber, so the conjectured equality would identify four with eight."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mitrovic-2025-conjecture-5-3"),
                    ResolutionKind.Refuted)))));
}
