using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class LabelledSettingDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many complete labelled settings can agree on two distinct doubled directions?",
        H("Exact grouped distance for separated labelled throat settings"),
        Blocks(
            Paragraph(Text("A nonempty menu contains N unit pre-rotations. Any two of their axes have nonzero determinant and nonzero dot product, so they are neither parallel nor perpendicular. A unit input direction is multiplied by each pre-rotation as a complex number. If its coordinates there are (x,y), the setting reports the ordered pair (15|y|/(34+16x),15|y|/(34−16x)). Count a whole setting as different whenever its ordered pairs differ. Write D for this count, U for the unit circle and S for the stated nonempty, separated menu conditions.")),
            Describe.Lean(DescribeId.Create("labelled-setting-distance"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/LabelledSettingDistance.exact_group_distance"),
                H("Every nonempty separated menu has minimum group distance N−1"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("S"), Sp, Implies, Sp, F.Id("min"), Underscore,
                    Grp(Seq(F.Id("v"), Sp, Neq, Sp, F.Id("w"), Comma, F.Id("v"), Comma, F.Id("w"), Sp, F.Id("in"), Sp, F.Id("U"))), Sp,
                    F.Id("D"), Open, F.Id("v"), Comma, F.Id("w"), Close, Sp, Eq, Sp, F.Id("N"), Minus, D(1)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For two equal ordered records at a single setting, clear the positive denominators in each of their two coordinate equalities. Adding the resulting equations gives equal vertical magnitudes. Subtraction then shows that the horizontal coordinates coincide or both vertical components vanish. In the second case distinct unit vectors on the same horizontal axis are antipodal. Thus for distinct nonantipodal inputs, agreement at two settings gives equality of their horizontal projections in two independent directions. Inverting that two-by-two system would give the same input.")),
                    Paragraph(Text("For antipodal inputs, matching at a setting requires the input to lie on its horizontal or vertical axis. If two such settings both match, they have parallel or perpendicular axes. This contradicts separation. Consequently at most one setting matches on any distinct pair. To attain that bound, choose a setting and take the two opposite input vectors mapping onto its horizontal axis. Both records there are (0,0). Every other setting differs, giving exactly N−1 differing groups, including zero for a singleton menu.")),
                    Paragraph(Text("The existing Hamming decoding theorem applies with the entire labelled pair as the alphabet symbol. Thus 2f+e<N−1 ensures uniqueness with f arbitrarily corrupted groups and e known erasures for the induced words. When N≥2, the geometric bound also makes the unit direction identifiable from its exact word. Sources for the geometric model and the general decoding statement are the registered experiment and D5/S3/Arith/Coding/ErrorErasureUniqueDecoding.error_erasure_unique_decoding. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357800841"))),
                DescribeRole.Theorem))));
}
