using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPEdgeReturnDocument : IScribeDocumentDefinition
{
    private const string OriginalLean = "https://github.com/the-omega-institute/trureturing/blob/163731448f61aa67cf491816005c6ac546f2ede2/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.lean";
    private const string CurrentLean = "https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.lean";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Edge return of oriented hyperideal seam unfoldings",
        H("Edge return of oriented hyperideal seam unfoldings"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-edge-normal-schur"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.normal_entries"),
                H("The edge-normal Gram has the physical angle numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Project both incident face rays away from the common two-endpoint Gram. The three residual entries have the same positive denominator. Their normalized mixed entry is exactly the physical cosine quotient, with its sign retained."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-edge-seam-signed-map"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.from_metric_side"),
                H("The actual omitted-coordinate sign fixes the normal map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Gram isometry carries the outgoing ray to the incoming ray and carries its perpendicular to the correct side. The sign of the omitted coordinate distinguishes the actual continuation from the other orthogonal completion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-edge-seam-full-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.metric_side_ring"),
                H("A full sector turn has trivial axial-normal return"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Angular increments add under successive seam maps. One genuine full turn removes the normal rotation. Both axial coordinates are fixed at every step, so no residual longitudinal translation or reversal remains. This statement is not a global metric quotient theorem."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Original projection, polar cuts and orientation"), Blocks(
                Paragraph(Text("In Wenlin Zhang’s original #41785 source, `axisProjection_solves` takes real `r,a,b` with `1 < r`. "
                    + "For `p = normalAxisProjection r a b = ((a+r*b)/(r^2-1), (r*a+b)/(r^2-1))`, it gives "
                    + "`p.1-r*p.2 = -a ∧ p.2-r*p.1 = -b`. These are the projection equations for the ordered endpoint Gram "
                    + "`[[1,-r],[-r,1]]` and pairings `(-a,-b)`. Subtracting this projection removes the axial pairings before taking the normal Gram. "
                    + $"[Original projection]({OriginalLean}#L172-L188)")),
                Paragraph(Text("For real `r` with `1 < r`, the original `polar_axis_rays` checks "
                    + "`1-r < 0 ∧ 2-2*r < 0 ∧ r-r*1 = 0 ∧ 1-r*r < 0 ∧ r*r+1-2*r*r < 0`. "
                    + "In the same Gram, `(1,1)` is timelike and strictly inside both polar cuts. The homogeneous ray `(r,1)` lies on the first cut, "
                    + "is strict at the other cut and is timelike. Exchanging the endpoint labels gives `(1,r)` on the second cut. "
                    + $"These are axis calculations before unit normalization. [Original polar calculation]({OriginalLean}#L206-L217)")),
                Paragraph(Text("The original `change_exit` assumes real `c,s` with `c^2+s^2 = 1`. The map `change c s (x,y) = (c*x+s*y,-s*x+c*y)` "
                    + "takes `outgoing c s = (c,s)` to `(1,0)` and `advance c s = (-s,c)` to `(0,1)`. "
                    + "For real `u,v,r` with `0 < u`, `0 < v` and `0 < r`, `omitted_sign` checks `-(1/(u*v)) < 0 ∧ 0 < -r * (-(1/(u*v)))`. "
                    + "Here `r` is the seam scale. The negative source coefficient for the forward perpendicular becomes positive across the face. "
                    + $"[Original ray calculation]({OriginalLean}#L18-L37) · [Original sign calculation]({OriginalLean}#L106-L115)")),
                Paragraph(Text("The pinned dev module retains the projection and normal entry definitions and `normal_entries` with `1 < r`. "
                    + "It also retains `uniquely_forced` for a real-linear map with unit source frame, exact exit-ray match and unit, perpendicular, "
                    + "positive forward image. `from_metric_side` uses mixed-dot preservation, the exact exit-ray match to `(1,0)`, "
                    + "`k > 0`, `r > 0`, `out < 0` and `k * (F (advance (cos a) (sin a))).2 = -r*out` to select `rotation a`. "
                    + "`travel_sum` equates the ordered rotation fold of any real angle list to rotation by its sum. "
                    + "With exact sum `2π`, `fullAxialNormalTurn` returns every axial-normal vector, "
                    + "and `metric_side_ring` gives the same return when every seam acts by its prescribed rotation on all normal inputs. "
                    + "The original frozen source checks `axisProjection_solves`, `polar_axis_rays`, `change_exit` and `omitted_sign`. "
                    + "These four declarations occur only at the historical revision in this comparison. "
                    + $"[Original checked endpoints]({OriginalLean}#L219-L226) · [Dev normal entries]({CurrentLean}#L157-L182) · "
                    + $"[Dev seam and return]({CurrentLean}#L18-L155)")))),
            new DocumentBlock.Section(H("Conditional application to the corrected 160-cell carrier"), Blocks(
                Paragraph(Text("Zhang’s written #41785 application uses the exact common length-cosh vector on the unchanged literal pairing "
                    + "to obtain a local hyperbolic atlas with totally geodesic boundary, conditional on the carrier geometry below. "
                    + "The delivered `physical_corrected_zero_with_face_transport` supplies the vector sought in #41215. It gives one `x` with "
                    + "`1+1/16384 < xᵢ < capR(rᵢ)` for every owner, `17/16 < xᵢ` for degree-six owners, angles in `(0,π)` and all 25 sums exactly `2π`. "
                    + "Use the owner’s length cosh as `r` in the axis Gram. The face transport uses complementary endpoint labels and the actual "
                    + "`faceMove` for all 320 face pairs (640 directions), transporting `cut` "
                    + "and `radialCosh` on `u f = v f = 0`. Interpreting the radial formula as cosh of distance requires timelike points on one Lorentz sheet. "
                    + "[Registered written application](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7516432295) · "
                    + "[Corrected carrier and face roles](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7471477115) · "
                    + "[Paired-face indexing](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.lean#L21-L37) · "
                    + "[Common vector and paired-face transport](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.lean#L425-L439)")),
                Paragraph(Text("Use those same lengths on genuine compact fully truncated cells, with their Lorentz realizations, future unit normalization "
                    + "and labelled hexagon isometries. `face_seam` gives an ambient extension and transports the normalized polar pairings for "
                    + "matched face Gram bases and supplied unit normals. `actual_endpoint_fibers` supplies the two complementary label classes for the literal face moves. "
                    + "To bind `GeometricTour`, the ambient seams must fix two independent ordered endpoint vectors, preserve the Lorentz form, "
                    + "match each unit exit ray to the next entrance vector with positive normal handedness, and close at the initial ray. "
                    + "The signed collar gives the generic side reversal. Matching the historical coefficient to the normalized rays of each literal seam "
                    + "and constructing the closed spatial tour at this `x` remain open. "
                    + "[Paired polar transport](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.lean#L162-L188) · "
                    + "[Endpoint labels](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.lean#L84-L100) · "
                    + "[Conditional ambient tour](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.lean#L235-L284) · "
                    + "[Signed collar](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.lean#L62-L82)")),
                Paragraph(Text("The angular development supplies the single-turn subdivision of positive sectors. The spatial chart still needs the "
                    + "two perpendicular polar cuts as ordered axial thresholds in Cartesian Fermi coordinates and one positive collar radius on the "
                    + "closed retained edge segment with all inactive supports strict. Its exact fibers must be the adjacent and closing seams off axis "
                    + "and the collapse of all angles at each fixed axial point on axis. Saturation in the literal quotient, edge-interior balls and "
                    + "endpoint halfballs, cap-side and corner compatibility, isometric chart transitions and agreement with the carrier path metric "
                    + "remain to be bound to this development. #42647 gives conditional local chart criteria with the actual carrier inputs open. "
                    + "[Angular fibers](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.lean#L208-L226) · "
                    + "[Cartesian cap context](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7475695985) · "
                    + "[#42647 scope](https://github.com/the-omega-institute/trureturing/pull/42647) · "
                    + "[Pinned cap and saturation criteria](https://github.com/the-omega-institute/trureturing/blob/60b99a34b99cef2950a9a1099b513ed40c7a2837/D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.lean#L140-L166) · "
                    + "[Written compact gluing criterion, §16](https://github.com/the-omega-institute/trureturing/blob/3449b2562bc004823f73e69f75cb04bc63e112f2/Library/notes/zhao2026cfmpincidence.md#L894-L916)")),
                Paragraph(Text("The #43220 draft supplies regular conical-deformation identities. Its regular attachment has cone angle equal "
                    + "to the owner degree times the common dihedral angle. The atlas passage in its PR body is conditional on #41215, "
                    + "and the local handedness addendum leaves the literal tour and chart open. Zhang’s companion comment gives written Lorentz "
                    + "signature, polar cuts, marked face isometries and related smooth edge and boundary geometry using a separate dyadic "
                    + "contraction for the common vector. "
                    + "The delivered #45663 preserves #41701’s determinant and collar placement. The application here concerns finite edges on this "
                    + "fixed carrier. Native spatial atlas and global metric quotient, general CFMP and ideal-end axial return remain open here. "
                    + "[#43220 body](https://github.com/the-omega-institute/trureturing/pull/43220) · "
                    + "[Pinned deformation source](https://github.com/the-omega-institute/trureturing/blob/2eff1f056e74a8433a70e9044001bbd9aa607fc9/D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.lean#L91-L155) · "
                    + "[Zhang’s companion](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7665544494) · "
                    + "[Delivered collar preservation](https://github.com/the-omega-institute/trureturing/blob/f6458f425dd8d9be77c2f0f77f54d9a2bb526eb4/Blueprint/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.scribe.cs#L20-L62)")),
                Paragraph(Text("For #41785 at the original pinned head, Wenlin Zhang (`AlyciaBHZ`) reports an independent rational replay of 25 owner rows, "
                    + "960 incidences and 50 directed circles, with 9,600 angle/Schur checks, 9,600 seam-flip checks, 9,600 side checks and "
                    + "19,200 polar checks. The public report gives the census. The original rational vectors, program and raw outputs remain unlocated, "
                    + "and these counts are preserved as reported evidence. The delivered face-key and endpoint-fiber checks and the companion’s "
                    + "dyadic contraction are separate evidence. [Zhang’s original replay report](https://github.com/the-omega-institute/trureturing/pull/41785)")))))));
}
