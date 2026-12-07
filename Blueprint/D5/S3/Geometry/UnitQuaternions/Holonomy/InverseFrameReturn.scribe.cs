using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class InverseFrameReturnDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026inverseframes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inverse-route return and calibration of frame statistics.",
        H("Inverse-route return and calibration of frame statistics"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("inverse-frame-return-event"),
                DeclarationHandle.Create(Module + "observed_inverse_product"),
                H("The observed return event"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The product of the two recorded transports is the identity exactly when the independently conjugated outward transports agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-frame-native-return"),
                DeclarationHandle.Create(Module + "native_return_formula"),
                H("Five exact collision laws"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Each independent frame uses identity with probability 1 − t and each of six oriented quarter turns with probability t/6. The five return probabilities for identity, axis half turn, quarter turn, body-diagonal third turn and edge half turn are 1, 1 − 4t/3 + 2t²/3, 1 − 4t/3 + 5t²/9, 1 − 2t + 4t²/3, and 1 − 2t + 11t²/9, respectively."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-frame-class-optimal"),
                DeclarationHandle.Create(Module + "edge_best"),
                H("Optimality of an edge half turn"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For a common slip rate strictly between zero and one, the actual independent-frame product returns strictly less often for an edge half turn than for any rotation in another class."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-frame-singular-variation"),
                DeclarationHandle.Create(Module + "edge_total_variation_at_singular"),
                H("The full-record separation at the singular slip rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For the shared-frame and independent-frame product laws on the same reference rotation R, total variation is one minus the independent return probability c_R(t). At an edge half turn and slip rate three quarters this is thirteen sixteenths. The identity event attains the distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-frame-calibration-event"),
                DeclarationHandle.Create(Module + "mixture_nonreturn_calibration"),
                H("Observed nonreturn under frame sharing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("An input-independent branch selects a shared frame with probability alpha. This branch always returns. Otherwise the independent draws can still agree by chance. The physical probability of nonreturn is the independent-frame fraction times the conditional nonreturn probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-frame-calibration-inverse"),
                DeclarationHandle.Create(Module + "calibration"),
                H("Exact recovery of slip and sharing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Use the same t and alpha, each in the unit interval, for both programs. Write e for the edge-half nonreturn rate and b for the third-turn rate. If d = e − b is positive, then t = 18d/(e + 11d) and 1 − alpha = (e + 11d)²/(36d). Zero difference occurs exactly at zero slip or certain sharing, and both rates vanish there."))),
                DescribeRole.Theorem),
            Paragraph(Text("The collision and calibration statements come from Auric and Lexa's Omega Unification. This development formalizes the original finite transport and event laws. "
                + "[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/zh/appendix-g-prototile-throat-readouts-part-2.md?plain=1#L27) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md?plain=1#L27) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437719687)")))));
}
