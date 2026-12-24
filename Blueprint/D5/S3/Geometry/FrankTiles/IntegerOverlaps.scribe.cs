using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class IntegerOverlapsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/IntegerOverlaps";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real digit-series tile, integer translates, and the overlap recursion.",
        H("The real digit tile and its integer overlaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("expansion"),
                DeclarationHandle.Create(Module + ".expansion"),
                H("Convergent real digit series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a stream w of digit codes, sum digitValue(k,w_j)·3^(-j-1) over natural j starting at zero. The digit values are bounded and the geometric weights sum to one half."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tile"),
                DeclarationHandle.Create(Module + ".tile"),
                H("The digit tile in the real line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The set is the range of the real expansion over every digit stream. It is the compact attractor of the three maps x ↦ (x+d)/3 with d in {-1,0,3k+1}, as in equations (1)–(2) of the source."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("overlap"),
                DeclarationHandle.Create(Module + ".overlap"),
                H("Integer-translate overlap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For integer s, the overlap O_s is the set of real x with x in K_k and x-s in K_k, equivalently the intersection of K_k with K_k+s."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("overlap-neg-eq-image"),
                DeclarationHandle.Create(Module + ".overlap_neg_eq_image"),
                H("Opposite overlap by translation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("O_(-s) is the image of O_s under x ↦ x-s. Thus folding signs preserves the geometry up to translation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mem-overlap-iff-forward"),
                DeclarationHandle.Create(Module + ".mem_overlap_iff_forward"),
                H("The signed overlap recursion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A real x lies in O_s exactly when some digit codes d,e give 3x-digitValue(k,e) in O_(3s+digitValue(k,d)-digitValue(k,e)). Splitting the first digits of the two series proves both directions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-nonempty-of-bounded"),
                DeclarationHandle.Create(Module + ".overlap_nonempty_of_bounded"),
                H("All core overlaps occur"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each integer s with |s| ≤ floor(M/2), O_s is nonempty. The bounded digit-pair recursion supplies two infinite series realizing the displacement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tile-bounds"),
                DeclarationHandle.Create(Module + ".tile_bounds"),
                H("The enclosing real interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every point lies between -1/2 and M/2, and constant digit streams give both extreme points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-displacement-bound"),
                DeclarationHandle.Create(Module + ".overlap_displacement_bound"),
                H("No larger displacements"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If O_s is nonempty, its absolute integer displacement is at most floor((M+1)/2), by the two endpoint bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-extreme-overlaps"),
                DeclarationHandle.Create(Module + ".odd_extreme_overlaps"),
                H("The two odd-M endpoint overlaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("If 2s=M+1, then O_s is the singleton {M/2} and O_(-s) the singleton {-1/2}. These are exactly the additional extremes when M is odd."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-nonempty-iff"),
                DeclarationHandle.Create(Module + ".overlap_nonempty_iff"),
                H("Exact integer overlap range"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every integer s, O_s is nonempty exactly when |s| ≤ floor((M+1)/2). The core is realized by infinite bounded paths, and any remaining extreme is attained by endpoint streams."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-extreme-forward"),
                DeclarationHandle.Create(Module + ".positive_extreme_forward"),
                H("Positive endpoint labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If 2s=M+1, the next-state overlap from s is nonempty exactly for codes d=2 and e=1, the actual digits -1 and M."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("negative-extreme-forward"),
                DeclarationHandle.Create(Module + ".negative_extreme_forward"),
                H("Negative endpoint labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If 2s=M+1, the next-state overlap from -s is nonempty exactly for codes d=1 and e=2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-expansion"),
                DeclarationHandle.Create(Module + ".continuous_expansion"),
                H("Continuity of the coding map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The digit-series expansion is continuous on the product of the finite digit alphabets because the partial sums converge uniformly by the geometric bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tile-is-compact"),
                DeclarationHandle.Create(Module + ".tile_isCompact"),
                H("Compactness of the digit tile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The finite digit alphabet is compact and the product of all digit coordinates is compact. Its image under the continuous expansion is compact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("word-homeomorph"),
                DeclarationHandle.Create(Module + ".wordHomeomorph"),
                H("Affine scaled tile image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a least-significant-first word w of length n, the affine homeomorphism sends y to (wordValue(k,w)+y)/3^n. Its inverse multiplies by 3^n and subtracts wordValue(k,w)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("word-homeomorph-apply"),
                DeclarationHandle.Create(Module + ".wordHomeomorph_apply"),
                H("Affine cylinder evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The word homeomorphism acts by (wordValue(k,w)+y)/3^n at every real y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("word-image-subset-tile"),
                DeclarationHandle.Create(Module + ".word_image_subset_tile"),
                H("Cylinder images lie in the tile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Applying the word homeomorphism to the whole tile gives a subset of the tile by attaching the reversed word as the chronological prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integer-translate"),
                DeclarationHandle.Create(Module + ".integerTranslate"),
                H("Integer translates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The translate at s consists of x for which x-s lies in the tile."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("integer-translate-i-union-eq-univ"),
                DeclarationHandle.Create(Module + ".integerTranslate_iUnion_eq_univ"),
                H("Integer translates cover the line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The union over all integer s of K_k+s is the entire real line. The complete digit residues give finite representatives, and compactness gives the limiting cover."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("closure-interior-tile"),
                DeclarationHandle.Create(Module + ".closure_interior_tile"),
                H("The tile is regular closed"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The closure of the interior equals the tile. Coverage by countably many closed integer translates and the Baire category theorem give nonempty interior, and the shrinking affine copies give interior points arbitrarily near every tile point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nonzero-overlap-indices"),
                DeclarationHandle.Create(Module + ".nonzeroOverlapIndices"),
                H("The nonzero overlap indices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the integer displacements in the full endpoint range, with zero removed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-nonzero-overlap-indices"),
                DeclarationHandle.Create(Module + ".mem_nonzeroOverlapIndices"),
                H("The finite boundary index set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The index set contains exactly the nonzero integers with nonempty overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frontier-tile-subset-overlaps"),
                DeclarationHandle.Create(Module + ".frontier_tile_subset_overlaps"),
                H("Every frontier point meets a translate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The frontier is contained in the union of the finitely many nonzero integer overlaps, using the integer coverage and local finiteness of translates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nonzero-integer-overlaps-have-empty-interior"),
                DeclarationHandle.Create(Module + ".NonzeroIntegerOverlapsHaveEmptyInterior"),
                H("The geometric overlap condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every nonzero integer overlap has empty interior in the real line."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("frontier-tile-eq-finite-union-overlaps"),
                DeclarationHandle.Create(Module + ".frontier_tile_eq_finite_union_overlaps"),
                H("Boundary equality under empty-interior overlaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If all nonzero integer overlaps have empty interior, then the frontier equals their finite union. Regular closedness shows why an interior intersection would contradict the hypothesis. The empty-interior condition is discharged by volume_overlap_eq_zero in OverlapCovers."))),
                DescribeRole.Theorem))));
}
