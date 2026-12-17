using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class SerradillaMerineroTriOrdinarizationStabilityParityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStabilityParity";
    private const string Digest = "Parity of small members of a numerical semigroup from a prefix count bound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/brasamoros2012ordinarization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Even nongaps from a dense semigroup prefix"),
        Blocks(
            Describe.Lean(DescribeId.Create("parity-of-high-ordinarization"),
                DeclarationHandle.Create(Gid + ".parity_of_high_ordinarization"),
                H("High ordinarization forces even membership up to genus"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For an additive submonoid of the natural numbers, the nongap prefix contains "
                        + "all members from zero through its endpoint, inclusive. Fix a natural number g. "
                        + "Assume the prefix through twice g has exactly g plus one members and three times the "
                        + "size of the prefix through g is at least g plus five. Then every member at most g is even.")),
                    Paragraph(Text("For a numerical semigroup of genus g, the Frobenius bound gives the first count. "
                        + "Bras-Amorós identifies the ordinarization number with the positive nongaps through g. "
                        + "With zero included in the prefix, the second bound is the lower bound on the ordinarization "
                        + "number in Lemma 11 of the cited arXiv version, page 8. The paper proves parity using "
                        + "Freiman's progression theorem. The Lean proof uses finite residue sumsets.")),
                    Paragraph(Text("Take the largest nongap a at most g and let B be the nongaps strictly below a. "
                        + "Fold the pairwise sums of B modulo a to form C. Lifting C by a packs three disjoint pieces "
                        + "into the prefix through twice g. These pieces are B, the lifted residues, and twice a. The count and the "
                        + "maximality of a give that C is proper, its size plus two is at most twice the size of B, "
                        + "and a is strictly less than three times the size of B.")),
                    Paragraph(Text("In the cyclic group modulo a, a subgroup of small expansion bounds the total "
                        + "deficit in the occupied quotient fibers. Additive closure and the deficit bound force "
                        + "the occupied classes to be closed under addition, after a separate sumset estimate "
                        + "rules out the exceptional pair of classes. Their inverse image is a proper subgroup "
                        + "containing B. The density bound forces index two, so a and every element of B are even.")),
                    Paragraph(Text("The tri-ordinarization stabilization proof applies this parity result at high "
                        + "depth and uses it to construct the adjacent-genus equivalence."))),
                DescribeRole.Theorem))));
}
