// N-master bus arbiter granting bursts of BL beats. The owner is stored twice:
// one-hot (drives the data mux) and binary (drives a checker mux).
module arbiter #(parameter N = 4, W = 8, BL = 4, STALL = 1, BUG = 0) (
    input clk, ready_in, input [N-1:0] req, input [N*W-1:0] din);
  localparam L = $clog2(N);
  localparam C = $clog2(BL);
  reg busy;
  reg [N-1:0] gnt;
  reg [L-1:0] own;
  reg [C-1:0] cnt;
  reg qv;
  reg [W-1:0] q1, q2;
  initial begin busy = 0; gnt = 0; own = 0; cnt = 0; qv = 0; end

  wire ready = ready_in || STALL == 0;
  reg [L-1:0] pick;         // fixed priority, lowest index first
  integer j;
  always @* begin
    pick = 0;
    for (j = N - 1; j >= 0; j = j - 1) if (req[j]) pick = j;
  end

  wire [W-1:0] mux [0:N];
  assign mux[0] = 0;
  genvar i;
  generate for (i = 0; i < N; i = i + 1) begin : master
    assign mux[i+1] = mux[i] | (din[i*W +: W] & {W{gnt[i]}});
  end endgenerate

  wire last = busy && ready && cnt == 0;
  always @(posedge clk) begin
    qv <= busy && ready;
    if (busy && ready) begin q1 <= mux[N]; q2 <= din >> (own * W); end
    if (!busy && |req) begin
      busy <= 1; gnt <= 1 << pick; own <= pick; cnt <= BL - 1;
    end else if (last && BUG != 0 && |req) begin
      gnt <= 1 << pick; cnt <= BL - 1;                  // BUG: own is left stale
    end else if (last) begin
      busy <= 0; gnt <= 0;
    end else if (busy && ready) cnt <= cnt - 1;
  end
  always @* assert (!qv || q1 == q2);
endmodule
